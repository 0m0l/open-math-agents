import OMAReductions.R_oeis_a046704_R1

/-!
# Proof of `oeis-a046704.R1.H3`: Uniform Boundedness of the Wider Gaussian Prime Sum

We prove `OMA.R_oeis_a046704_R1.H3` unconditionally via a self-contained elementary 1D Selberg
upper-bound sieve:
1. For any interval `[a, a + L)` (`L ≥ 1`) and any sieve level `z ≥ 1`, Selberg's quadratic form
   with optimal weights `λ_d` (`λ_1 = 1`, `|λ_d| ≤ 1`) gives
   `#([a, a + L) ∩ Primes) ≤ L / log (z + 1) + z^2 + z`.
2. Grouping primes `q` into unit buckets `u = ⌊2 √q⌋` (`q ∈ [u^2/4, u^2/4 + u + 2)`) and taking
   `z = ⌊u^(1/4)⌋` (`Nat.sqrt (Nat.sqrt u)`) for `u ≥ 16` yields the uniform bucket bound
   `∑_{⌊2√q⌋ = u} (log q / √q) ≤ 48` for every `u : ℕ`.
3. Weighting each bucket by the maximum of `gaussianPDFReal 0 (22/3) (2√q - c)` and summing two
   finite geometric tails gives a uniform constant `M : ℝ≥0` valid for all `n : ℕ`.
-/

namespace GaussianPrimeBound

open MeasureTheory ProbabilityTheory Finset ArithmeticFunction
open scoped ENNReal NNReal BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/- ### 1. Counting multiples in a half-open integer interval -/

lemma card_multiples_Ico_eq (a L m : ℕ) (hm : 0 < m) :
    ((Finset.Ico a (a + L)).filter (fun n => m ∣ n)).card =
      (a + L + m - 1) / m - (a + m - 1) / m := by
  let q₁ := (a + m - 1) / m
  let q₂ := (a + L + m - 1) / m
  have hle_iff : ∀ x k : ℕ, x ≤ k * m ↔ (x + m - 1) / m ≤ k := by
    intro x k
    have hdm := Nat.div_add_mod (x + m - 1) m
    have hlt := Nat.mod_lt (x + m - 1) hm
    constructor
    · intro hxk
      by_contra h
      have hgt : k + 1 ≤ (x + m - 1) / m := by omega
      have hmul : m * (k + 1) ≤ m * ((x + m - 1) / m) := Nat.mul_le_mul_left m hgt
      have hkm : m * k = k * m := Nat.mul_comm m k
      have hmk1 : m * (k + 1) = k * m + m := by rw [Nat.mul_add, Nat.mul_one, hkm]
      omega
    · intro hqk
      have hmul : m * ((x + m - 1) / m) ≤ m * k := Nat.mul_le_mul_left m hqk
      have hkm : m * k = k * m := Nat.mul_comm m k
      omega
  have hcard : ((Finset.Ico a (a + L)).filter (fun n => m ∣ n)).card =
      (Finset.Ico q₁ q₂).card := by
    symm
    refine Finset.card_bij (fun k _ => k * m) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨(hle_iff a k).mpr hk.1, ?_⟩, dvd_mul_left m k⟩
      by_contra hge
      have h1 : a + L ≤ k * m := by omega
      have h2 := (hle_iff (a + L) k).mp h1
      omega
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hm heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, Nat.mul_comm k m⟩
      simp only [Finset.mem_Ico]
      refine ⟨(hle_iff a k).mp (by simpa [Nat.mul_comm] using hn.1.1), ?_⟩
      by_contra hge
      have h1 : q₂ ≤ k := by omega
      have h2 := (hle_iff (a + L) k).mpr h1
      have hkm : k * m = m * k := Nat.mul_comm k m
      omega
  rw [hcard, Nat.card_Ico]

lemma abs_card_multiples_Ico_sub_le (a L m : ℕ) (hm : 0 < m) :
    |(((Finset.Ico a (a + L)).filter (fun n => m ∣ n)).card : ℝ) - (L : ℝ) / (m : ℝ)| ≤ 1 := by
  rw [card_multiples_Ico_eq a L m hm]
  set q₁ := (a + m - 1) / m
  set q₂ := (a + L + m - 1) / m
  have hqle : q₁ ≤ q₂ := Nat.div_le_div_right (by omega)
  have h1 : m * q₁ + (a + m - 1) % m = a + m - 1 := Nat.div_add_mod (a + m - 1) m
  have h1m := Nat.mod_lt (a + m - 1) hm
  have h2 : m * q₂ + (a + L + m - 1) % m = a + L + m - 1 := Nat.div_add_mod (a + L + m - 1) m
  have h2m := Nat.mod_lt (a + L + m - 1) hm
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : ((q₂ - q₁ : ℕ) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := Nat.cast_sub hqle
  rw [hsub, abs_le]
  have h1r : (m : ℝ) * (q₁ : ℝ) ≤ (a : ℝ) + (m : ℝ) - 1 ∧
      (a : ℝ) + (m : ℝ) - 1 < (m : ℝ) * (q₁ : ℝ) + (m : ℝ) := by
    have ha1 : m * q₁ ≤ a + m - 1 := by omega
    have ha2 : a + m - 1 < m * q₁ + m := by omega
    have h1' : ((m * q₁ : ℕ) : ℝ) ≤ ((a + m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr ha1
    have h2' : ((a + m - 1 : ℕ) : ℝ) < ((m * q₁ + m : ℕ) : ℝ) := Nat.cast_lt.mpr ha2
    have hcast : ((a + m - 1 : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) - 1 := by
      have hge1 : 1 ≤ a + m := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
    push_cast at h1' h2'
    rw [hcast] at h1' h2'
    exact ⟨h1', h2'⟩
  have h2r : (m : ℝ) * (q₂ : ℝ) ≤ (a : ℝ) + (L : ℝ) + (m : ℝ) - 1 ∧
      (a : ℝ) + (L : ℝ) + (m : ℝ) - 1 < (m : ℝ) * (q₂ : ℝ) + (m : ℝ) := by
    have hb1 : m * q₂ ≤ a + L + m - 1 := by omega
    have hb2 : a + L + m - 1 < m * q₂ + m := by omega
    have h1' : ((m * q₂ : ℕ) : ℝ) ≤ ((a + L + m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hb1
    have h2' : ((a + L + m - 1 : ℕ) : ℝ) < ((m * q₂ + m : ℕ) : ℝ) := Nat.cast_lt.mpr hb2
    have hcast : ((a + L + m - 1 : ℕ) : ℝ) = (a : ℝ) + (L : ℝ) + (m : ℝ) - 1 := by
      have hge1 : 1 ≤ a + L + m := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    push_cast at h1' h2'
    rw [hcast] at h1' h2'
    exact ⟨h1', h2'⟩
  constructor
  · have hmul : -(m : ℝ) ≤ ((q₂ : ℝ) - (q₁ : ℝ)) * (m : ℝ) - (L : ℝ) := by linarith
    have := div_le_div_of_nonneg_right hmul hmr.le
    rw [neg_div, div_self hmr.ne', sub_div, mul_div_cancel_right₀ _ hmr.ne'] at this
    exact this
  · have hmul : ((q₂ : ℝ) - (q₁ : ℝ)) * (m : ℝ) - (L : ℝ) ≤ (m : ℝ) := by linarith
    have := div_le_div_of_nonneg_right hmul hmr.le
    rw [div_self hmr.ne', sub_div, mul_div_cancel_right₀ _ hmr.ne'] at this
    exact this

/- ### 2. Arithmetic identities for Möbius and Euler totient -/

lemma sum_divisors_moebius_real (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => ((μ : ArithmeticFunction ℝ) x) * ((ζ : ArithmeticFunction ℝ) y))] at h
  have hsimp : ∑ d ∈ m.divisors, ((μ : ArithmeticFunction ℝ) d) * ((ζ : ArithmeticFunction ℝ) (m / d)) =
      ∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdiv_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) (Nat.pos_of_mem_divisors hd)
    simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
  rw [hsimp] at h
  simpa [ArithmeticFunction.one_apply] using h

lemma coprime_div_of_squarefree {d k : ℕ} (hd : Squarefree d) (hk : k ∣ d) :
    Nat.Coprime k (d / k) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd k (d / k)
  have hg1 : g ∣ k := Nat.gcd_dvd_left k (d / k)
  have hg2 : g ∣ d / k := Nat.gcd_dvd_right k (d / k)
  have hgg : g * g ∣ d := by
    have := Nat.mul_dvd_mul hg1 hg2
    rwa [Nat.mul_div_cancel' hk] at this
  exact Nat.isUnit_iff.mp (hd g hgg)

lemma squarefree_div_totient_eq_sum {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ k ∈ d.divisors, ((Nat.totient k : ℝ)⁻¹) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hφd : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd0)
  rw [div_eq_iff hφd.ne']
  rw [Finset.sum_mul]
  have hterm : ∀ k ∈ d.divisors, ((Nat.totient k : ℝ)⁻¹) * (Nat.totient d : ℝ) =
      (Nat.totient (d / k) : ℝ) := by
    intro k hk
    have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have hφk : (0 : ℝ) < (Nat.totient k : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk0)
    have hcop := coprime_div_of_squarefree hd hkd
    have hmul : Nat.totient d = Nat.totient k * Nat.totient (d / k) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hkd]
      exact Nat.totient_mul hcop
    rw [hmul, Nat.cast_mul]
    field_simp [hφk.ne']
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ k ∈ d.divisors, (Nat.totient (d / k) : ℝ) =
      ∑ r ∈ d.divisors, (Nat.totient r : ℝ) := by
    refine Finset.sum_bij (fun k _ => d / k) ?_ ?_ ?_ ?_
    · intro k hk
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hd.ne_zero⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk₂)
      have hpos : 0 < d / k₁ := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors hk₁))
        (Nat.pos_of_mem_divisors hk₁)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
    · intro r hr
      refine ⟨d / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), hd.ne_zero⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hd.ne_zero
    · intro _ _; rfl
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient d]

lemma totient_eq_prod_primeFactors_sub_one {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hnat : Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod]
    rw [Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hfac : r.factorization p = 1 := by
      have hpos : 0 < r.factorization p := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]) |> Nat.pos_of_ne_zero
      have hle : r.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ r.factorization p := by omega
        have hpow : p ^ 2 ∣ r := (hp_prime.pow_dvd_iff_le_factorization hr0).mpr h2
        have hpp : p * p ∣ r := by simpa [sq] using hpow
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hr p hpp))
      omega
    rw [hfac]
    simp
  rw [hnat, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

lemma geom_prime_sum_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, (((p : ℝ) ^ e)⁻¹) ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have htel : ((p : ℝ) - 1) * ∑ e ∈ Finset.Icc 1 z, (((p : ℝ) ^ e)⁻¹) =
      1 - ((p : ℝ) ^ z)⁻¹ := by
    induction z with
    | zero => simp
    | succ z ih =>
      have hsplit : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
      have hpz : (p : ℝ) ^ z ≠ 0 := pow_ne_zero z hp0.ne'
      rw [pow_succ]
      field_simp [hp0.ne', hpz]
      ring
  have hle1 : ((p : ℝ) - 1) * ∑ e ∈ Finset.Icc 1 z, (((p : ℝ) ^ e)⁻¹) ≤ 1 := by
    rw [htel]
    have : (0 : ℝ) ≤ ((p : ℝ) ^ z)⁻¹ := by positivity
    linarith
  have := div_le_div_of_nonneg_right hle1 hp1.le
  rw [mul_div_cancel_left₀ _ hp1.ne', one_div] at this
  exact this

/- ### 3. Selberg denominator `G(z)` lower bound -/

def selbergG (z : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 z, (((μ r : ℤ) : ℝ) ^ 2) / (Nat.totient r : ℝ)

lemma selbergG_eq_sum_squarefree (z : ℕ) :
    selbergG z = ∑ r ∈ (Finset.Icc 1 z).filter Squarefree, ((Nat.totient r : ℝ)⁻¹) := by
  unfold selbergG
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : Squarefree r
  · rw [if_pos hr]
    have h1 : (μ r : ℤ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hr
    have h1r : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    rw [h1r, one_div]
  · rw [if_neg hr, moebius_eq_zero_of_not_squarefree hr]
    simp

def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

lemma rad_dvd (k : ℕ) : rad k ∣ k := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ k) → (∏ p ∈ S, p) ∣ k := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hS
      rw [Finset.prod_insert hps]
      have hp : p.Prime ∧ p ∣ k := hS p (Finset.mem_insert_self p s)
      have hs : (∏ q ∈ s, q) ∣ k := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp := (hS q (Finset.mem_insert_of_mem hq)).1
        exact (Nat.coprime_primes hp.1 hqp).mpr fun heq => hps (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hs
  exact hgen k.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : Squarefree (∏ q ∈ s, q) := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp := hS q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hp hqp).mpr fun heq => hps (heq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hs⟩

lemma rad_squarefree (k : ℕ) : Squarefree (rad k) :=
  squarefree_prod_primes k.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp

lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hprod0 : (∏ q ∈ s, q) ≠ 0 :=
      (Finset.prod_pos fun q hq => (hS q (Finset.mem_insert_of_mem hq)).pos).ne'
    rw [Nat.primeFactors_mul hp.ne_zero hprod0, hp.primeFactors,
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]
    ext x
    simp

lemma primeFactors_rad (k : ℕ) : (rad k).primeFactors = k.primeFactors :=
  primeFactors_prod_primes k.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp

lemma sum_inv_rad_eq_le (z r : ℕ) (hr : Squarefree r) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), ((k : ℝ)⁻¹) ≤
      (Nat.totient r : ℝ)⁻¹ := by
  classical
  let S := r.primeFactors
  have hprod_bound : ∏ p ∈ S, ∑ e ∈ Finset.Icc 1 z, (((p : ℝ) ^ e)⁻¹) ≤
      (Nat.totient r : ℝ)⁻¹ := by
    rw [totient_eq_prod_primeFactors_sub_one hr, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro p hp
    exact geom_prime_sum_le (Nat.prime_of_mem_primeFactors hp) z
  refine le_trans ?_ hprod_bound
  rw [Finset.prod_sum]
  let A := (Finset.Icc 1 z).filter (fun k => rad k = r)
  let B := S.pi (fun _ => Finset.Icc 1 z)
  let φ : ℕ → ∀ p ∈ S, ℕ := fun k p _ => k.factorization p
  have hmem : ∀ k ∈ A, φ k ∈ B := by
    intro k hk
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have hpf : k.primeFactors = S := by
      dsimp only [S]
      rw [← hk.2, primeFactors_rad]
    simp only [B, Finset.mem_pi, Finset.mem_Icc, φ]
    intro p hp
    have hpk : p ∈ k.primeFactors := hpf.symm ▸ hp
    have hp_prime := Nat.prime_of_mem_primeFactors hpk
    have hpos : 0 < k.factorization p := by
      have : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
    have hpow_le : p ^ (k.factorization p) ≤ k :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
    have hlt_pow : k.factorization p < 2 ^ (k.factorization p) := Nat.lt_two_pow_self
    have h2_le : 2 ^ (k.factorization p) ≤ p ^ (k.factorization p) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    exact ⟨hpos, by omega⟩
  have hval : ∀ k ∈ A, (∏ p ∈ S.attach, (((p.1 : ℝ) ^ (φ k p.1 p.2))⁻¹)) = (k : ℝ)⁻¹ := by
    intro k hk
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have hpf : k.primeFactors = S := by
      dsimp only [S]
      rw [← hk.2, primeFactors_rad]
    rw [Finset.prod_inv_distrib]
    congr 1
    have hnat : ∏ p ∈ S.attach, p.1 ^ (φ k p.1 p.2) = k := by
      have h1 : ∏ p ∈ S.attach, p.1 ^ (k.factorization p.1) = ∏ p ∈ S, p ^ (k.factorization p) :=
        Finset.prod_attach S (fun p => p ^ (k.factorization p))
      rw [h1, ← hpf]
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk0
    conv_rhs => rw [← hnat]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by simp [Nat.cast_pow]
  have hinj : Set.InjOn φ (A : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hk₁0 : k₁ ≠ 0 := by omega
    have hk₂0 : k₂ ≠ 0 := by omega
    have hpf₁ : k₁.primeFactors = S := by dsimp only [S]; rw [← hk₁.2, primeFactors_rad]
    have hpf₂ : k₂.primeFactors = S := by dsimp only [S]; rw [← hk₂.2, primeFactors_rad]
    have h1 : k₁ = ∏ p ∈ S, p ^ (k₁.factorization p) := by
      rw [← hpf₁]
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hk₁0).symm
    have h2 : k₂ = ∏ p ∈ S, p ^ (k₂.factorization p) := by
      rw [← hpf₂]
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hk₂0).symm
    rw [h1, h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hfp : φ k₁ p hp = φ k₂ p hp := by
      exact congrFun (congrFun heq p) hp
    simp only [φ] at hfp
    rw [hfp]
  calc
    ∑ k ∈ A, (k : ℝ)⁻¹
        = ∑ k ∈ A, ∏ p ∈ S.attach, (((p.1 : ℝ) ^ (φ k p.1 p.2))⁻¹) := by
          refine Finset.sum_congr rfl fun k hk => (hval k hk).symm
    _ = ∑ f ∈ A.image φ, ∏ p ∈ S.attach, (((p.1 : ℝ) ^ (f p.1 p.2))⁻¹) := by
          symm
          exact Finset.sum_image hinj
    _ ≤ ∑ f ∈ B, ∏ p ∈ S.attach, (((p.1 : ℝ) ^ (f p.1 p.2))⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
          exact hmem k hk

lemma log_succ_le_selbergG (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ selbergG z := by
  have hlog : Real.log ((z : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 z, ((k : ℝ)⁻¹) := by
    induction z with
    | zero => simp
    | succ z ih =>
      have hsplit : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
      have hz2 : (0 : ℝ) < (z : ℝ) + 2 := by positivity
      have hstep : Real.log (((z : ℝ) + 1) + 1) - Real.log ((z : ℝ) + 1) ≤ (((z : ℝ) + 1)⁻¹) := by
        rw [← Real.log_div (by positivity) hz1.ne']
        have hdiv : (((z : ℝ) + 1) + 1) / ((z : ℝ) + 1) = 1 + (((z : ℝ) + 1)⁻¹) := by
          field_simp [hz1.ne']
        rw [hdiv]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ((z : ℝ) + 1)⁻¹)
        linarith
      push_cast
      linarith
  refine le_trans hlog ?_
  rw [selbergG_eq_sum_squarefree]
  have hpart : ∑ k ∈ Finset.Icc 1 z, ((k : ℝ)⁻¹) =
      ∑ r ∈ (Finset.Icc 1 z).filter Squarefree,
        ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), ((k : ℝ)⁻¹) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rad)]
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨rad_pos k, le_trans (Nat.le_of_dvd (by omega) (rad_dvd k)) hk.2⟩,
      rad_squarefree k⟩
  rw [hpart]
  refine Finset.sum_le_sum fun r hr => ?_
  exact sum_inv_rad_eq_le z r (Finset.mem_filter.mp hr).2

lemma selbergG_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergG z := by
  have h1 : (0 : ℝ) < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  exact lt_of_lt_of_le h1 (log_succ_le_selbergG z)

/- ### 4. Selberg optimal weights and upper-bound sieve -/

def selbergXi (z r : ℕ) : ℝ :=
  ((μ r : ℤ) : ℝ) / (selbergG z * (Nat.totient r : ℝ))

def selbergLam (z d : ℕ) : ℝ :=
  (d : ℝ) * ∑ r ∈ (Finset.Icc 1 z).filter (fun r => d ∣ r),
    ((μ (r / d) : ℤ) : ℝ) * selbergXi z r

lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam selbergXi
  have hfilt : (Finset.Icc 1 z).filter (fun r => 1 ∣ r) = Finset.Icc 1 z := by
    ext r; simp
  rw [hfilt, Nat.cast_one, one_mul]
  have hsum : ∑ r ∈ Finset.Icc 1 z, ((μ (r / 1) : ℤ) : ℝ) *
      (((μ r : ℤ) : ℝ) / (selbergG z * (Nat.totient r : ℝ))) =
      (selbergG z)⁻¹ * selbergG z := by
    unfold selbergG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.div_one]
    ring
  rw [hsum, inv_mul_cancel₀ (selbergG_pos hz).ne']

lemma sum_selbergLam_div {z s : ℕ} (hs : s ∈ Finset.Icc 1 z) :
    ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d), selbergLam z d / (d : ℝ) =
      selbergXi z s := by
  have hs_pos : 0 < s := by simp only [Finset.mem_Icc] at hs; omega
  have hstep1 : ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d), selbergLam z d / (d : ℝ) =
      ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d),
        ∑ r ∈ (Finset.Icc 1 z).filter (fun r => d ∣ r),
          ((μ (r / d) : ℤ) : ℝ) * selbergXi z r := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      exact Nat.cast_ne_zero.mpr (by omega)
    unfold selbergLam
    rw [mul_div_cancel_left₀ _ hd0]
  rw [hstep1]
  -- Swap the order of summation over d and r
  have hswap : ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d),
        ∑ r ∈ (Finset.Icc 1 z).filter (fun r => d ∣ r), ((μ (r / d) : ℤ) : ℝ) * selbergXi z r =
      ∑ r ∈ (Finset.Icc 1 z).filter (fun r => s ∣ r),
        selbergXi z r * ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d ∧ d ∣ r),
          ((μ (r / d) : ℤ) : ℝ) := by
    trans ∑ d ∈ Finset.Icc 1 z, ∑ r ∈ Finset.Icc 1 z,
        if s ∣ d ∧ d ∣ r then ((μ (r / d) : ℤ) : ℝ) * selbergXi z r else 0
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsd : s ∣ d
      · rw [if_pos hsd, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => by simp [hsd]
      · rw [if_neg hsd]
        symm
        exact Finset.sum_eq_zero fun r _ => by simp [hsd]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hsr : s ∣ r
      · rw [if_pos hsr, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      · rw [if_neg hsr]
        exact Finset.sum_eq_zero fun d _ => by
          rw [if_neg]; intro h; exact hsr (dvd_trans h.1 h.2)
  rw [hswap]
  have hinner : ∀ r ∈ (Finset.Icc 1 z).filter (fun r => s ∣ r),
      ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d ∧ d ∣ r), ((μ (r / d) : ℤ) : ℝ) =
        if r = s then 1 else 0 := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    have hr0 : 0 < r := by omega
    have hq_pos : 0 < r / s := Nat.div_pos (Nat.le_of_dvd hr0 hr.2) hs_pos
    have hbij : ∑ d ∈ (Finset.Icc 1 z).filter (fun d => s ∣ d ∧ d ∣ r), ((μ (r / d) : ℤ) : ℝ) =
        ∑ t ∈ (r / s).divisors, ((μ t : ℤ) : ℝ) := by
      refine Finset.sum_bij (fun d _ => r / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        rcases hd.2.1 with ⟨k, rfl⟩
        rcases hd.2.2 with ⟨t, ht⟩
        have hrt : r = s * (k * t) := by rw [ht]; ring
        have hdiv_s : r / s = k * t := by
          rw [hrt, Nat.mul_div_cancel_left _ hs_pos]
        have hdiv_d : r / (s * k) = t := by
          rw [ht, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv_s, hdiv_d]
        exact dvd_mul_left t k
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.2.2
        have h2 := Nat.mul_div_cancel' hd₂.2.2
        have hpos : 0 < r / d₁ := Nat.div_pos (Nat.le_of_dvd hr0 hd₁.2.2) (by omega)
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
      · intro t ht
        have htd : t ∣ r / s := Nat.dvd_of_mem_divisors ht
        have ht0 : 0 < t := Nat.pos_of_mem_divisors ht
        rcases htd with ⟨k, hk⟩
        have hrsk : r = s * k * t := by
          have := Nat.mul_div_cancel' hr.2
          rw [hk] at this
          linarith
        have hk0 : 0 < k := by
          by_contra h
          have hk0' : k = 0 := by omega
          rw [hk0'] at hrsk; omega
        have hsk_pos : 0 < s * k := Nat.mul_pos hs_pos hk0
        have hsk_le : s * k ≤ r := Nat.le_of_dvd hr0 ⟨t, hrsk⟩
        refine ⟨s * k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hsk_pos, le_trans hsk_le hr.1.2⟩, dvd_mul_right s k, ⟨t, hrsk⟩⟩
        · rw [hrsk, Nat.mul_div_cancel_left t hsk_pos]
      · intro _ _; rfl
    rw [hbij, sum_divisors_moebius_real (r / s) hq_pos]
    have hiff : r / s = 1 ↔ r = s := by
      constructor
      · intro h
        have := Nat.mul_div_cancel' hr.2
        rw [h, mul_one] at this
        exact this.symm
      · intro h; rw [h, Nat.div_self hs_pos]
    simp [hiff]
  rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
  simp [hs]

lemma abs_selbergLam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ Finset.Icc 1 z) :
    |selbergLam z d| ≤ 1 := by
  have hd_pos : 0 < d := by simp only [Finset.mem_Icc] at hd; omega
  have hd_le : d ≤ z := (Finset.mem_Icc.mp hd).2
  have hGpos : 0 < selbergG z := selbergG_pos hz
  by_cases hsf : Squarefree d
  · -- Rewrite `selbergLam z d` by factoring out `d / φ(d)` and `μ(d)`
    have hrew : selbergLam z d =
        (((μ d : ℤ) : ℝ) / selbergG z) * ((d : ℝ) / (Nat.totient d : ℝ)) *
          ∑ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Nat.Coprime m d ∧ Squarefree m),
            ((Nat.totient m : ℝ)⁻¹) := by
      unfold selbergLam selbergXi
      have hbij : ∑ r ∈ (Finset.Icc 1 z).filter (fun r => d ∣ r),
            ((μ (r / d) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (selbergG z * (Nat.totient r : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (z / d),
            ((μ m : ℤ) : ℝ) * (((μ (d * m) : ℤ) : ℝ) / (selbergG z * (Nat.totient (d * m) : ℝ))) := by
        refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) hd_pos,
            Nat.div_le_div_right hr.1.2⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_filter] at hr₁ hr₂
          have h1 := Nat.mul_div_cancel' hr₁.2
          have h2 := Nat.mul_div_cancel' hr₂.2
          rw [← h1, ← h2, heq]
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hdm_le : d * m ≤ z :=
            le_trans (Nat.mul_le_mul_left d hm.2) (Nat.mul_div_le z d)
          exact ⟨⟨Nat.mul_pos hd_pos (by omega), hdm_le⟩, dvd_mul_right d m⟩
        · intro r hr
          simp only [Finset.mem_filter] at hr
          rw [Nat.mul_div_cancel' hr.2]
      rw [hbij]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hcm : Nat.Coprime m d ∧ Squarefree m
      · rw [if_pos hcm]
        have hcop_dm : Nat.Coprime d m := hcm.1.symm
        have hmu_mul : μ (d * m) = μ d * μ m :=
          isMultiplicative_moebius.map_mul_of_coprime hcop_dm
        have hphi_mul : Nat.totient (d * m) = Nat.totient d * Nat.totient m :=
          Nat.totient_mul hcop_dm
        have hmu_sq : ((μ m : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree hcm.2
        rw [hmu_mul, hphi_mul]
        push_cast
        have hφd : (Nat.totient d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
        have hφm : (Nat.totient m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hcm.2.ne_zero)).ne'
        field_simp [hGpos.ne', hφd, hφm]
        exact hmu_sq
      · rw [if_neg hcm]
        have hnsf : ¬ Squarefree (d * m) := by
          intro hdm
          apply hcm
          refine ⟨?_, hdm.of_mul_right⟩
          rw [Nat.coprime_iff_gcd_eq_one]
          set g := Nat.gcd m d
          have hgg : g * g ∣ d * m :=
            Nat.mul_dvd_mul (Nat.gcd_dvd_right m d) (Nat.gcd_dvd_left m d)
          exact Nat.isUnit_iff.mp (hdm g hgg)
        rw [moebius_eq_zero_of_not_squarefree hnsf]
        simp
    rw [hrew, squarefree_div_totient_eq_sum hsf]
    rw [abs_mul, abs_mul]
    have hmu_abs : |((μ d : ℤ) : ℝ) / selbergG z| = (selbergG z)⁻¹ := by
      rw [abs_div, abs_of_pos hGpos]
      have h1 : |((μ d : ℤ) : ℝ)| = 1 := by
        exact_mod_cast abs_moebius_eq_one_of_squarefree hsf
      rw [h1, one_div]
    rw [hmu_abs]
    have hnonneg1 : 0 ≤ ∑ k ∈ d.divisors, ((Nat.totient k : ℝ)⁻¹) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnonneg2 : 0 ≤ ∑ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Nat.Coprime m d ∧ Squarefree m),
        ((Nat.totient m : ℝ)⁻¹) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2, mul_assoc]
    -- Show product of sums is bounded by `selbergG z`
    let Mset := (Finset.Icc 1 (z / d)).filter (fun m => Nat.Coprime m d ∧ Squarefree m)
    have hprod_le : (∑ k ∈ d.divisors, ((Nat.totient k : ℝ)⁻¹)) *
          (∑ m ∈ Mset, ((Nat.totient m : ℝ)⁻¹)) ≤ selbergG z := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', selbergG_eq_sum_squarefree]
      let P := d.divisors ×ˢ Mset
      have hrew_prod : ∑ p ∈ P, ((Nat.totient p.1 : ℝ)⁻¹) * ((Nat.totient p.2 : ℝ)⁻¹) =
          ∑ p ∈ P, ((Nat.totient (p.1 * p.2) : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [P, Mset, Finset.mem_product, Finset.mem_filter] at hp
        have hkd : p.1 ∣ d := Nat.dvd_of_mem_divisors hp.1
        have hcop : Nat.Coprime p.1 p.2 := (hp.2.2.1.coprime_dvd_right hkd).symm
        rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv]
      rw [hrew_prod]
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (P : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, P, Mset, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
        have hk1 : p₁.1 ∣ d := Nat.dvd_of_mem_divisors hp₁.1
        have hk2 : p₂.1 ∣ d := Nat.dvd_of_mem_divisors hp₂.1
        have hgcd_eq : ∀ (a b : ℕ), a ∣ d → Nat.Coprime b d → Nat.gcd (a * b) d = a := by
          intro a b ha hcop
          apply Nat.dvd_antisymm
          · have hg1 : Nat.gcd (a * b) d ∣ a * b := Nat.gcd_dvd_left _ _
            have hg2 : Nat.gcd (a * b) d ∣ d := Nat.gcd_dvd_right _ _
            have hcop_gb : Nat.Coprime (Nat.gcd (a * b) d) b :=
              (hcop.coprime_dvd_right hg2).symm
            exact hcop_gb.dvd_of_dvd_mul_right hg1
          · exact Nat.dvd_gcd (dvd_mul_right a b) ha
        have hg1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := hgcd_eq p₁.1 p₁.2 hk1 hp₁.2.2.1
        have hg2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := hgcd_eq p₂.1 p₂.2 hk2 hp₂.2.2.1
        have hp1_eq : p₁.1 = p₂.1 := by rw [← hg1, heq, hg2]
        have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors hp₁.1
        have hp2_eq : p₁.2 = p₂.2 := by
          rw [hp1_eq] at heq
          exact Nat.eq_of_mul_eq_mul_left (by rwa [← hp1_eq]) heq
        exact Prod.ext hp1_eq hp2_eq
      have hsub : P.image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ (Finset.Icc 1 z).filter Squarefree := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨⟨k, m⟩, hkm, rfl⟩
        simp only [P, Mset, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hkm
        have hkd : k ∣ d := Nat.dvd_of_mem_divisors hkm.1
        have hk0 : 0 < k := Nat.pos_of_mem_divisors hkm.1
        have hkle : k ≤ d := Nat.le_of_dvd hd_pos hkd
        have hkm_le : k * m ≤ z :=
          le_trans (Nat.mul_le_mul hkle hkm.2.1.2) (Nat.mul_div_le z d)
        have hcop : Nat.Coprime k m := (hkm.2.2.1.coprime_dvd_right hkd).symm
        have hsf_k : Squarefree k := hsf.squarefree_of_dvd hkd
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hk0 (by omega), hkm_le⟩,
          (Nat.squarefree_mul hcop).mpr ⟨hsf_k, hkm.2.2.2⟩⟩
      calc
        ∑ p ∈ P, ((Nat.totient (p.1 * p.2) : ℝ)⁻¹)
            = ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2), ((Nat.totient r : ℝ)⁻¹) := by
              symm; exact Finset.sum_image hinj
        _ ≤ ∑ r ∈ (Finset.Icc 1 z).filter Squarefree, ((Nat.totient r : ℝ)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc
      (selbergG z)⁻¹ * ((∑ k ∈ d.divisors, ((Nat.totient k : ℝ)⁻¹)) *
          (∑ m ∈ Mset, ((Nat.totient m : ℝ)⁻¹)))
          ≤ (selbergG z)⁻¹ * selbergG z :=
            mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hGpos.le)
      _ = 1 := inv_mul_cancel₀ hGpos.ne'
  · -- If `d` is not squarefree, `selbergLam z d = 0`
    have hzero : selbergLam z d = 0 := by
      unfold selbergLam selbergXi
      have hsum0 : ∑ r ∈ (Finset.Icc 1 z).filter (fun r => d ∣ r),
          ((μ (r / d) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (selbergG z * (Nat.totient r : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hdr : d ∣ r := (Finset.mem_filter.mp hr).2
        have hnr : ¬ Squarefree r := fun hsr => hsf (hsr.squarefree_of_dvd hdr)
        rw [moebius_eq_zero_of_not_squarefree hnr]
        simp
      rw [hsum0, mul_zero]
    rw [hzero, abs_zero]
    norm_num

lemma selberg_quadForm_eq {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) = (selbergG z)⁻¹ := by
  have hterm : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
      selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ r ∈ (Finset.Icc 1 z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
          (Nat.totient r : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    simp only [Finset.mem_Icc] at hd₁ hd₂
    have h10 : 0 < d₁ := by omega
    have h20 : 0 < d₂ := by omega
    have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h10
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos h10 h20
    have hfilt : (Finset.Icc 1 z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hr1, _⟩, h⟩
        exact ⟨h, hgcd_pos.ne'⟩
      · rintro ⟨h, _⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h.1 h10
        have hr_le : r ≤ z := le_trans (Nat.le_of_dvd h10 h.1) hd₁.2
        exact ⟨⟨hr_pos, hr_le⟩, h⟩
    rw [hfilt, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    have hprod : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have h1r : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h10.ne'
    have h2r : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h20.ne'
    have hlr : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlcm_pos.ne'
    field_simp [h1r, h2r, hlr]
    linear_combination selbergLam z d₁ * selbergLam z d₂ * hprod.symm
  rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂]
  -- Swap sums to outer sum over `r ∈ Icc 1 z`
  have hswap : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        ∑ r ∈ (Finset.Icc 1 z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
          (Nat.totient r : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) =
      ∑ r ∈ Finset.Icc 1 z, (Nat.totient r : ℝ) *
        (∑ d ∈ (Finset.Icc 1 z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
    have h1 : ∀ d₁ d₂,
        ∑ r ∈ (Finset.Icc 1 z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
          (Nat.totient r : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) =
        ∑ r ∈ Finset.Icc 1 z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (Nat.totient r : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := fun _ _ => Finset.sum_filter _ _
    simp_rw [h1]
    rw [Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases h1r : r ∣ d₁
    · rw [if_pos h1r, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h2r : r ∣ d₂
      · simp [h1r, h2r]; ring
      · simp [h1r, h2r]
    · rw [if_neg h1r]
      exact Finset.sum_eq_zero fun d₂ _ => by simp [h1r]
  rw [hswap]
  have hdiag : ∑ r ∈ Finset.Icc 1 z, (Nat.totient r : ℝ) *
        (∑ d ∈ (Finset.Icc 1 z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ)) ^ 2 =
      ∑ r ∈ Finset.Icc 1 z, (Nat.totient r : ℝ) * (selbergXi z r) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [sum_selbergLam_div hr]
  rw [hdiag]
  have hGpos := selbergG_pos hz
  have hfin : ∑ r ∈ Finset.Icc 1 z, (Nat.totient r : ℝ) * (selbergXi z r) ^ 2 =
      (selbergG z)⁻¹ * (selbergG z)⁻¹ * selbergG z := by
    unfold selbergXi selbergG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : 0 < r := by simp only [Finset.mem_Icc] at hr; omega
    have hφr : (Nat.totient r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr0).ne'
    field_simp [hGpos.ne', hφr]
  rw [hfin, mul_assoc, inv_mul_cancel₀ hGpos.ne', mul_one]

theorem selberg_prime_interval_bound (a L z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Ico a (a + L)).filter Nat.Prime).card : ℝ) ≤
      (L : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 + (z : ℝ) := by
  let I := Finset.Ico a (a + L)
  let P := I.filter Nat.Prime
  let P₁ := P.filter (fun p => p ≤ z)
  let P₂ := P.filter (fun p => z < p)
  have hP_card : P.card = P₁.card + P₂.card := by
    have hdisj : Disjoint P₁ P₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P₁ ∪ P₂ = P := by
      ext p
      simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h : p ≤ z; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hP1_le : P₁.card ≤ z := by
    have hsub : P₁ ⊆ Finset.Icc 1 z := by
      intro p hp
      simp only [P₁, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.2.one_le, hp.2⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  -- For `p ∈ P₂`, the Selberg square is `1`
  have hP2_le : (P₂.card : ℝ) ≤
      ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 := by
    have hsub : P₂ ⊆ I := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    calc
      (P₂.card : ℝ) = ∑ _p ∈ P₂, (1 : ℝ) := by simp
      _ = ∑ p ∈ P₂, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hgt : z < p := (Finset.mem_filter.mp hp).2
        have hfilt : (Finset.Icc 1 z).filter (fun d => d ∣ p) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hdz⟩, hdp⟩
            rcases hprime.eq_one_or_self_of_dvd d hdp with rfl | rfl
            · rfl
            · omega
          · rintro rfl
            exact ⟨⟨le_rfl, hz⟩, one_dvd p⟩
        rw [hfilt, Finset.sum_singleton, selbergLam_one hz, one_pow]
      _ ≤ ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  -- Expand the Selberg square sum over `I`
  have hexpand : ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) := by
    have hsq : ∀ n ∈ I,
        (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            if Nat.lcm d₁ d₂ ∣ n then selbergLam z d₁ * selbergLam z d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h))]
      · rw [if_neg h1]
        symm
        exact Finset.sum_eq_zero fun d₂ _ =>
          if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h))
    rw [Finset.sum_congr rfl hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound expanded sum by main term + remainder
  have hmain_err : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) ≤
      (L : ℝ) / selbergG z + (z : ℝ) ^ 2 := by
    have hsplit : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) ≤
          (L : ℝ) * (selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) + 1 := by
      intro d₁ hd₁ d₂ hd₂
      simp only [Finset.mem_Icc] at hd₁ hd₂
      have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos (by omega) (by omega)
      have herr := abs_card_multiples_Ico_sub_le a L (Nat.lcm d₁ d₂) hlcm_pos
      have hlam1 := abs_selbergLam_le_one hz (Finset.mem_Icc.mpr hd₁)
      have hlam2 := abs_selbergLam_le_one hz (Finset.mem_Icc.mpr hd₂)
      set c := (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ))
      set m := (Nat.lcm d₁ d₂ : ℝ)
      have hdiff : selbergLam z d₁ * selbergLam z d₂ * c -
          (L : ℝ) * (selbergLam z d₁ * selbergLam z d₂ / m) =
          selbergLam z d₁ * selbergLam z d₂ * (c - (L : ℝ) / m) := by ring
      have habs : |selbergLam z d₁ * selbergLam z d₂ * (c - (L : ℝ) / m)| ≤ 1 := by
        rw [abs_mul, abs_mul]
        calc
          |selbergLam z d₁| * |selbergLam z d₂| * |c - (L : ℝ) / m|
              ≤ 1 * 1 * 1 := by
                refine mul_le_mul (mul_le_mul hlam1 hlam2 (abs_nonneg _) (by norm_num)) herr
                  (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hle := (abs_le.mp habs).2
      linarith
    calc
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ))
          ≤ ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              ((L : ℝ) * (selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) + 1) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hsplit d₁ hd₁ d₂ hd₂
      _ = (L : ℝ) * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) + (z : ℝ) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
            ring
      _ = (L : ℝ) / selbergG z + (z : ℝ) ^ 2 := by
            rw [selberg_quadForm_eq hz, div_eq_mul_inv]
  have hlog_pos : (0 : ℝ) < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hdiv_le : (L : ℝ) / selbergG z ≤ (L : ℝ) / Real.log ((z : ℝ) + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg L) hlog_pos (log_succ_le_selbergG z)
  have hP1r : (P₁.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hP1_le
  rw [show (P.card : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) by exact_mod_cast hP_card]
  linarith [hP2_le, hexpand, hmain_err, hdiv_le, hP1r]

/- ### 5. Uniform bucket bound `∑_{⌊2√q⌋ = u} log q / √q ≤ 48` -/

lemma log_div_sqrt_le_two (q : ℕ) (hq : 1 ≤ q) :
    Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤ 2 := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsq : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqr
  have hlog : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
    rw [Real.log_sqrt hqr.le]; ring
  have hle : Real.log (Real.sqrt (q : ℝ)) ≤ Real.sqrt (q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hsq]
  rw [hlog, div_le_iff₀ hsq]
  linarith

def primeBucket (u : ℕ) : Finset ℕ :=
  (Finset.Ico (u ^ 2 / 4) (u ^ 2 / 4 + (u + 2))).filter
    (fun q => q.Prime ∧ Nat.floor (2 * Real.sqrt (q : ℝ)) = u)

lemma mem_primeBucket_of_prime {q : ℕ} (hq : q.Prime) :
    q ∈ primeBucket (Nat.floor (2 * Real.sqrt (q : ℝ))) := by
  set u := Nat.floor (2 * Real.sqrt (q : ℝ))
  have hnonneg : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by positivity
  have hu_le : (u : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := Nat.floor_le hnonneg
  have hu_lt : 2 * Real.sqrt (q : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq_le : (u : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    have := mul_self_le_mul_self (Nat.cast_nonneg u) hu_le
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith [Real.sq_sqrt hq0]
  have hsq_lt : 4 * (q : ℝ) < ((u : ℝ) + 1) ^ 2 := by
    have := mul_self_lt_mul_self hnonneg hu_lt
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith [Real.sq_sqrt hq0]
  have hnat_le : u ^ 2 ≤ 4 * q := by exact_mod_cast hsq_le
  have hnat_lt : 4 * q < (u + 1) ^ 2 := by
    have : ((4 * q : ℕ) : ℝ) < (((u + 1) ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  simp only [primeBucket, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, hq, rfl⟩
  · omega
  · have h1 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    omega

lemma primeBucket_weight_le (u : ℕ) :
    ∑ q ∈ primeBucket u, Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤ 48 := by
  by_cases hu : u < 16
  · have hcard : (primeBucket u).card ≤ u + 2 := by
      calc (primeBucket u).card
          ≤ (Finset.Ico (u ^ 2 / 4) (u ^ 2 / 4 + (u + 2))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = u + 2 := by simp
    have hsum : ∑ q ∈ primeBucket u, Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤
        ((primeBucket u).card : ℝ) * 2 := by
      calc ∑ q ∈ primeBucket u, Real.log (q : ℝ) / Real.sqrt (q : ℝ)
          ≤ ∑ _q ∈ primeBucket u, (2 : ℝ) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hp : q.Prime := (Finset.mem_filter.mp hq).2.1
            exact log_div_sqrt_le_two q hp.one_le
        _ = ((primeBucket u).card : ℝ) * 2 := by simp
    have hcr : ((primeBucket u).card : ℝ) ≤ 17 := by
      have : (primeBucket u).card ≤ 17 := by omega
      exact_mod_cast this
    linarith
  · have hu16 : 16 ≤ u := by omega
    have hur : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu16
    have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
    have hlogu_pos : (0 : ℝ) < Real.log (u : ℝ) := Real.log_pos (by linarith)
    -- Choose `z = ⌊u^(1/4)⌋`
    let s := Nat.sqrt u
    let z := Nat.sqrt s
    have hs4 : 4 ≤ s := by
      change 4 ≤ Nat.sqrt u
      exact Nat.le_sqrt.mpr (by omega)
    have hz2 : 2 ≤ z := by
      change 2 ≤ Nat.sqrt s
      exact Nat.le_sqrt.mpr (by omega)
    have hz1 : 1 ≤ z := by omega
    have hz_sq_le_s : z ^ 2 ≤ s := by
      simpa [sq] using Nat.sqrt_le s
    have hs_sq_le_u : s ^ 2 ≤ u := by
      simpa [sq] using Nat.sqrt_le u
    have hu_lt_z14 : u < (z + 1) ^ 4 := by
      have h1 : s < (z + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt s
        nlinarith
      have h2 : u < (s + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt u
        nlinarith
      have h3 : s + 1 ≤ (z + 1) ^ 2 := by omega
      calc u < (s + 1) ^ 2 := h2
        _ ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = (z + 1) ^ 4 := by ring
    -- `log u < 4 * log (z + 1)`
    have hlog_cmp : Real.log (u : ℝ) ≤ 4 * Real.log ((z : ℝ) + 1) := by
      have hle : (u : ℝ) ≤ ((z : ℝ) + 1) ^ 4 := by
        have : ((u : ℕ) : ℝ) < (((z + 1) ^ 4 : ℕ) : ℝ) := Nat.cast_lt.mpr hu_lt_z14
        push_cast at this
        linarith
      calc Real.log (u : ℝ) ≤ Real.log (((z : ℝ) + 1) ^ 4) := Real.log_le_log hu_pos hle
        _ = 4 * Real.log ((z : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hlogz_pos : (0 : ℝ) < Real.log ((z : ℝ) + 1) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      linarith
    -- `z^2 + z ≤ 4 * u / log u`
    have hz_err : (z : ℝ) ^ 2 + (z : ℝ) ≤ 4 * (u : ℝ) / Real.log (u : ℝ) := by
      have hz1r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      have hz_le_z2 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
      have hz2_le_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt (u : ℝ) := by
        have h1 : (z : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hz_sq_le_s
        have h2 : (s : ℝ) ≤ Real.sqrt (u : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg s) hu_pos.le]
          exact_mod_cast hs_sq_le_u
        linarith
      have hlog_le_2sqrt : Real.log (u : ℝ) ≤ 2 * Real.sqrt (u : ℝ) := by
        have hsq_pos : (0 : ℝ) < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_pos
        have := Real.log_le_sub_one_of_pos hsq_pos
        rw [Real.log_sqrt hu_pos.le] at this
        linarith
      rw [le_div_iff₀ hlogu_pos]
      have hsq2 : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) := Real.mul_self_sqrt hu_pos.le
      have h1 : ((z : ℝ) ^ 2 + (z : ℝ)) * Real.log (u : ℝ) ≤
          (2 * Real.sqrt (u : ℝ)) * (2 * Real.sqrt (u : ℝ)) := by
        refine mul_le_mul (by linarith) hlog_le_2sqrt hlogu_pos.le (by positivity)
      linarith
    -- Cardinality bound on `primeBucket u`
    have hcard_le : ((primeBucket u).card : ℝ) ≤ 12 * (u : ℝ) / Real.log (u : ℝ) := by
      have hsub : primeBucket u ⊆ (Finset.Ico (u ^ 2 / 4) (u ^ 2 / 4 + (u + 2))).filter Nat.Prime := by
        intro q hq
        simp only [primeBucket, Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.1⟩
      have h1 : ((primeBucket u).card : ℝ) ≤
          (((Finset.Ico (u ^ 2 / 4) (u ^ 2 / 4 + (u + 2))).filter Nat.Prime).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h2 := selberg_prime_interval_bound (u ^ 2 / 4) (u + 2) z hz1
      have hL_le : ((u + 2 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by push_cast; linarith
      have hmain : ((u + 2 : ℕ) : ℝ) / Real.log ((z : ℝ) + 1) ≤
          8 * (u : ℝ) / Real.log (u : ℝ) := by
        rw [div_le_div_iff₀ hlogz_pos hlogu_pos]
        calc ((u + 2 : ℕ) : ℝ) * Real.log (u : ℝ)
            ≤ (2 * (u : ℝ)) * (4 * Real.log ((z : ℝ) + 1)) :=
              mul_le_mul hL_le hlog_cmp hlogu_pos.le (by positivity)
          _ = 8 * (u : ℝ) * Real.log ((z : ℝ) + 1) := by ring
      have htot : (8 * (u : ℝ) / Real.log (u : ℝ)) + (4 * (u : ℝ) / Real.log (u : ℝ)) =
          12 * (u : ℝ) / Real.log (u : ℝ) := by ring
      linarith [h1, h2, hmain, hz_err, htot]
    -- Pointwise bound on each term in `primeBucket u`
    have hterm_le : ∀ q ∈ primeBucket u,
        Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤ 4 * Real.log (u : ℝ) / (u : ℝ) := by
      intro q hq
      simp only [primeBucket, Finset.mem_filter] at hq
      have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.2.1.pos
      have hnonneg : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by positivity
      have hu_le : (u : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
        rw [← hq.2.2]; exact Nat.floor_le hnonneg
      have hu_lt : 2 * Real.sqrt (q : ℝ) < (u : ℝ) + 1 := by
        rw [← hq.2.2]; exact Nat.lt_floor_add_one _
      have hq_le_u2 : (q : ℝ) ≤ (u : ℝ) ^ 2 := by
        have h1 : 2 * Real.sqrt (q : ℝ) ≤ 2 * (u : ℝ) := by linarith
        have h2 : Real.sqrt (q : ℝ) ≤ (u : ℝ) := by linarith
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
        rwa [Real.mul_self_sqrt hqr.le, ← sq] at this
      have hlogq : Real.log (q : ℝ) ≤ 2 * Real.log (u : ℝ) := by
        calc Real.log (q : ℝ) ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hqr hq_le_u2
          _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqr
      rw [div_le_div_iff₀ hsqrt_pos hu_pos]
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.2.1.one_le)
      calc Real.log (q : ℝ) * (u : ℝ)
          ≤ (2 * Real.log (u : ℝ)) * (2 * Real.sqrt (q : ℝ)) :=
            mul_le_mul hlogq hu_le hu_pos.le (by positivity)
        _ = 4 * Real.log (u : ℝ) * Real.sqrt (q : ℝ) := by ring
    calc
      ∑ q ∈ primeBucket u, Real.log (q : ℝ) / Real.sqrt (q : ℝ)
          ≤ ∑ _q ∈ primeBucket u, (4 * Real.log (u : ℝ) / (u : ℝ)) :=
            Finset.sum_le_sum hterm_le
      _ = ((primeBucket u).card : ℝ) * (4 * Real.log (u : ℝ) / (u : ℝ)) := by simp
      _ ≤ (12 * (u : ℝ) / Real.log (u : ℝ)) * (4 * Real.log (u : ℝ) / (u : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 48 := by field_simp [hu_pos.ne', hlogu_pos.ne']; ring

/- ### 6. Gaussian bucket summation and final theorem -/

lemma gaussianPDFReal_bucket_le (v : ℝ≥0) (hv : (1 : ℝ) ≤ (v : ℝ)) (c : ℝ) (u q : ℕ)
    (hu : Nat.floor (2 * Real.sqrt (q : ℝ)) = u) :
    gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - c) ≤
      Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by linarith
  have h2piv : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hinv_le : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ h2piv
  unfold gaussianPDFReal
  simp only [sub_zero]
  set k : ℤ := Int.floor c
  set d : ℕ := Int.natAbs ((u : ℤ) - k) - 1
  have hd_le : (d : ℝ) ≤ (2 * Real.sqrt (q : ℝ) - c) ^ 2 := by
    have hk1 : (k : ℝ) ≤ c := Int.floor_le c
    have hk2 : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
    have hu1 : (u : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
      rw [← hu]; exact Nat.floor_le (by positivity)
    have hu2 : 2 * Real.sqrt (q : ℝ) < (u : ℝ) + 1 := by
      rw [← hu]; exact Nat.lt_floor_add_one _
    by_cases hsmall : Int.natAbs ((u : ℤ) - k) ≤ 1
    · have hd0 : d = 0 := by omega
      rw [hd0, Nat.cast_zero]
      exact sq_nonneg _
    · have hge2 : 2 ≤ Int.natAbs ((u : ℤ) - k) := by omega
      have habs_ge : (d : ℝ) ≤ |2 * Real.sqrt (q : ℝ) - c| := by
        have htri : |(u : ℝ) - (k : ℝ)| ≤ |2 * Real.sqrt (q : ℝ) - c| + 1 := by
          by_cases hle : (k : ℤ) ≤ (u : ℤ)
          · have hkr : (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonneg (by linarith)]
            have h1 : (u : ℝ) - (k : ℝ) ≤ (2 * Real.sqrt (q : ℝ) - c) + 1 := by linarith
            linarith [le_abs_self (2 * Real.sqrt (q : ℝ) - c)]
          · have hkr : (u : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (u : ℤ) < k)
            rw [abs_of_neg (by linarith)]
            have h1 : -((u : ℝ) - (k : ℝ)) ≤ -(2 * Real.sqrt (q : ℝ) - c) + 1 := by linarith
            linarith [neg_le_abs (2 * Real.sqrt (q : ℝ) - c)]
        have hnatabs : |(u : ℝ) - (k : ℝ)| = ((Int.natAbs ((u : ℤ) - k) : ℕ) : ℝ) := by
          have : (u : ℝ) - (k : ℝ) = (((u : ℤ) - k : ℤ) : ℝ) := by push_cast; ring
          rw [this, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hdcast : (d : ℝ) = ((Int.natAbs ((u : ℤ) - k) : ℕ) : ℝ) - 1 := by
          dsimp only [d]
          rw [Nat.cast_sub (by omega : 1 ≤ Int.natAbs ((u : ℤ) - k)), Nat.cast_one]
        linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        have : 1 ≤ d := by omega
        exact_mod_cast this
      calc (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        _ ≤ |2 * Real.sqrt (q : ℝ) - c| ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) habs_ge 2
        _ = (2 * Real.sqrt (q : ℝ) - c) ^ 2 := sq_abs _
  have hexp : Real.exp (-(2 * Real.sqrt (q : ℝ) - c) ^ 2 / (2 * (v : ℝ))) ≤
      Real.exp (-(d : ℝ) / (2 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(2 * Real.sqrt (q : ℝ) - c) ^ 2 / (2 * (v : ℝ)))
        ≤ 1 * Real.exp (-(d : ℝ) / (2 * (v : ℝ))) :=
          mul_le_mul hinv_le hexp (Real.exp_pos _).le (by norm_num)
    _ = Real.exp (-(d : ℝ) / (2 * (v : ℝ))) := one_mul _

lemma sum_exp_bucket_le (v : ℝ≥0) (hv : (0 : ℝ) < (v : ℝ)) (c : ℝ) (U : ℕ) :
    ∑ u ∈ Finset.range U,
        Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) ≤
      3 + 2 * (1 - Real.exp (-(1 : ℝ) / (2 * (v : ℝ))))⁻¹ := by
  classical
  let k : ℤ := Int.floor c
  let r : ℝ := Real.exp (-(1 : ℝ) / (2 * (v : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div]
    exact neg_lt_zero.mpr (by positivity))
  have hr_pow : ∀ d : ℕ, Real.exp (-(d : ℝ) / (2 * (v : ℝ))) = r ^ d := by
    intro d
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let A : Finset ℕ := (Finset.range U).filter (fun u : ℕ => Int.natAbs ((u : ℤ) - k) ≤ 1)
  let B : Finset ℕ := (Finset.range U).filter (fun u : ℕ => k + 2 ≤ (u : ℤ))
  let C : Finset ℕ := (Finset.range U).filter (fun u : ℕ => (u : ℤ) ≤ k - 2)
  have hcover : Finset.range U ⊆ A ∪ (B ∪ C) := by
    intro u hu
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : Int.natAbs ((u : ℤ) - k) ≤ 1
    · exact Or.inl ⟨hu, h1⟩
    · refine Or.inr ?_
      by_cases h2 : k + 2 ≤ (u : ℤ)
      · exact Or.inl ⟨hu, h2⟩
      · exact Or.inr ⟨hu, by omega⟩
  have hA : ∑ u ∈ A, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) ≤ 3 := by
    have hcardA : A.card ≤ 3 := by
      let S : Finset ℤ := {k - 1, k, k + 1}
      have hcardS : S.card ≤ 3 := by
        calc S.card ≤ ({k, k + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({k + 1} : Finset ℤ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      have hinj : Set.InjOn (fun u : ℕ => (u : ℤ)) (A : Set ℕ) :=
        fun _ _ _ _ h => Int.ofNat.inj h
      have hsub : A.image (fun u : ℕ => (u : ℤ)) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have h1 : Int.natAbs ((u : ℤ) - k) ≤ 1 := (Finset.mem_filter.mp hu).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        omega
      calc A.card = (A.image (fun u : ℕ => (u : ℤ))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
        _ ≤ 3 := hcardS
    calc ∑ u ∈ A, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))
        ≤ ∑ _u ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [hr_pow]
          exact pow_le_one₀ hr_pos.le hr_lt1.le
      _ = (A.card : ℝ) := by simp
      _ ≤ 3 := by exact_mod_cast hcardA
  have hgeom : ∀ (T : Finset ℕ), ∑ j ∈ T, r ^ j ≤ (1 - r)⁻¹ := by
    intro T
    let M := T.sup id + 1
    have hsub : T ⊆ Finset.range M := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    calc ∑ j ∈ T, r ^ j
        ≤ ∑ j ∈ Finset.range M, r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr_pos.le _
      _ = (1 - r ^ M) / (1 - r) := by
          rw [geom_sum_eq hr_lt1.ne]
          have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
          have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
          field_simp [hne, hne']
          ring
      _ ≤ 1 / (1 - r) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          have : 0 ≤ r ^ M := pow_nonneg hr_pos.le M
          linarith
      _ = (1 - r)⁻¹ := one_div _
  have hB : ∑ u ∈ B, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) ≤
      (1 - r)⁻¹ := by
    let φ : ℕ → ℕ := fun u => Int.natAbs ((u : ℤ) - k) - 1
    have hinj : Set.InjOn φ (B : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : k + 2 ≤ (u₁ : ℤ) := (Finset.mem_filter.mp hu₁).2
      have h2 : k + 2 ≤ (u₂ : ℤ) := (Finset.mem_filter.mp hu₂).2
      simp only [φ] at heq
      omega
    calc ∑ u ∈ B, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))
        = ∑ u ∈ B, r ^ (φ u) := Finset.sum_congr rfl fun u _ => hr_pow (φ u)
      _ = ∑ j ∈ B.image φ, r ^ j := (Finset.sum_image hinj).symm
      _ ≤ (1 - r)⁻¹ := hgeom _
  have hC : ∑ u ∈ C, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) ≤
      (1 - r)⁻¹ := by
    let φ : ℕ → ℕ := fun u => Int.natAbs ((u : ℤ) - k) - 1
    have hinj : Set.InjOn φ (C : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : (u₁ : ℤ) ≤ k - 2 := (Finset.mem_filter.mp hu₁).2
      have h2 : (u₂ : ℤ) ≤ k - 2 := (Finset.mem_filter.mp hu₂).2
      simp only [φ] at heq
      omega
    calc ∑ u ∈ C, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))
        = ∑ u ∈ C, r ^ (φ u) := Finset.sum_congr rfl fun u _ => hr_pow (φ u)
      _ = ∑ j ∈ C.image φ, r ^ j := (Finset.sum_image hinj).symm
      _ ≤ (1 - r)⁻¹ := hgeom _
  have hnn : ∀ u, 0 ≤ Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) :=
    fun _ => (Real.exp_pos _).le
  have hdisj_BC : Disjoint B C := by
    refine Finset.disjoint_left.mpr fun u huB huC => ?_
    have h1 := (Finset.mem_filter.mp huB).2
    have h2 := (Finset.mem_filter.mp huC).2
    omega
  have hdisj_A : Disjoint A (B ∪ C) := by
    refine Finset.disjoint_left.mpr fun u huA huBC => ?_
    have hA1 := (Finset.mem_filter.mp huA).2
    rcases Finset.mem_union.mp huBC with huB | huC
    · have h1 := (Finset.mem_filter.mp huB).2; omega
    · have h2 := (Finset.mem_filter.mp huC).2; omega
  calc
    ∑ u ∈ Finset.range U,
        Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))
        ≤ ∑ u ∈ A ∪ (B ∪ C),
            Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun u _ _ => hnn u
    _ = (∑ u ∈ A, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))) +
          ((∑ u ∈ B, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))) +
           (∑ u ∈ C, Real.exp (- (((Int.natAbs ((u : ℤ) - k) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))))) := by
          rw [Finset.sum_union hdisj_A, Finset.sum_union hdisj_BC]
    _ ≤ 3 + ((1 - r)⁻¹ + (1 - r)⁻¹) := add_le_add hA (add_le_add hB hC)
    _ = 3 + 2 * (1 - r)⁻¹ := by ring

lemma prime_gaussian_sum_le (v : ℝ≥0) (hv : (1 : ℝ) ≤ (v : ℝ)) (c : ℝ) (N : ℕ) :
    ∑ q ∈ (Finset.range N).filter Nat.Prime,
        (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - c) ≤
      48 * (3 + 2 * (1 - Real.exp (-(1 : ℝ) / (2 * (v : ℝ))))⁻¹) := by
  let S := (Finset.range N).filter Nat.Prime
  let U := 2 * N + 2
  have hmaps : ∀ q ∈ S, Nat.floor (2 * Real.sqrt (q : ℝ)) ∈ Finset.range U := by
    intro q hq
    have hqN : q < N := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    have hsq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hlt : 2 * Real.sqrt (q : ℝ) < (U : ℝ) := by
      have : (q : ℝ) < (N : ℝ) := by exact_mod_cast hqN
      have hU : (U : ℝ) = 2 * (N : ℝ) + 2 := by push_cast [U]; ring
      linarith
    exact Finset.mem_range.mpr ((Nat.floor_lt (by positivity)).mpr hlt)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket : ∀ u ∈ Finset.range U,
      ∑ q ∈ S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u),
          (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - c) ≤
        48 * Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) := by
    intro u _
    let E := Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ)))
    have hE_nn : 0 ≤ E := (Real.exp_pos _).le
    have hsub : S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u) ⊆ primeBucket u := by
      intro q hq
      have hp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hfl : Nat.floor (2 * Real.sqrt (q : ℝ)) = u := (Finset.mem_filter.mp hq).2
      rw [← hfl]
      exact mem_primeBucket_of_prime hp
    calc
      ∑ q ∈ S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u),
          (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - c)
          ≤ ∑ q ∈ S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u),
              (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * E := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            have hfl : Nat.floor (2 * Real.sqrt (q : ℝ)) = u := (Finset.mem_filter.mp hq).2
            have hwnn : 0 ≤ Real.log (q : ℝ) / Real.sqrt (q : ℝ) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left (gaussianPDFReal_bucket_le v hv c u q hfl) hwnn
      _ = (∑ q ∈ S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u),
            Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * E := by rw [Finset.sum_mul]
      _ ≤ (∑ q ∈ primeBucket u, Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * E := by
            refine mul_le_mul_of_nonneg_right ?_ hE_nn
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
            have hp : q.Prime := (Finset.mem_filter.mp hq).2.1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Real.sqrt_nonneg _)
      _ ≤ 48 * E := mul_le_mul_of_nonneg_right (primeBucket_weight_le u) hE_nn
  calc
    ∑ u ∈ Finset.range U,
        ∑ q ∈ S.filter (fun q : ℕ => Nat.floor (2 * Real.sqrt (q : ℝ)) = u),
          (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - c)
        ≤ ∑ u ∈ Finset.range U,
            48 * Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) :=
          Finset.sum_le_sum hbucket
    _ = 48 * ∑ u ∈ Finset.range U,
            Real.exp (- (((Int.natAbs ((u : ℤ) - Int.floor c) - 1 : ℕ) : ℝ)) / (2 * (v : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ 48 * (3 + 2 * (1 - Real.exp (-(1 : ℝ) / (2 * (v : ℝ))))⁻¹) :=
          mul_le_mul_of_nonneg_left (sum_exp_bucket_le v (by linarith) c U) (by norm_num)

lemma toMeasure_finset_sum {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → FiniteMeasure α) :
    ((∑ i ∈ s, f i : FiniteMeasure α) : Measure α) = ∑ i ∈ s, (f i : Measure α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, FiniteMeasure.toMeasure_add, ih]

theorem H3_proof : OMA.R_oeis_a046704_R1.H3 := by
  let variance : ℝ≥0 := 11 / 6
  let v : ℝ≥0 := 2 * (2 * variance)
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by
    have hv_eq : (v : ℝ) = 22 / 3 := by
      dsimp only [v, variance]
      push_cast
      norm_num
    rw [hv_eq]
    norm_num
  let Mreal : ℝ := 48 * (3 + 2 * (1 - Real.exp (-(1 : ℝ) / (2 * (v : ℝ))))⁻¹)
  have hMnn : 0 ≤ Mreal := by
    dsimp only [Mreal]
    have hlt : Real.exp (-(1 : ℝ) / (2 * (v : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
    have hinv : 0 ≤ (1 - Real.exp (-(1 : ℝ) / (2 * (v : ℝ))))⁻¹ :=
      inv_nonneg.mpr (by linarith)
    linarith
  refine ⟨Real.toNNReal Mreal, fun n => ?_⟩
  let coordinate : ℕ → ℝ := fun k => 2 * Real.sqrt ((9 / 2 : ℝ) * Real.log k / Real.log 10)
  let N : ℕ := ⌊(coordinate n) ^ 2⌋₊ + 1
  let S : Finset ℕ := (Finset.range N).filter Nat.Prime
  let f : ℕ → FiniteMeasure ℝ := fun q =>
    ⟨(Real.toNNReal (Real.log q / Real.sqrt q)) • Measure.dirac (2 * Real.sqrt q - coordinate n),
      inferInstance⟩
  change ∫⁻ x, gaussianPDF 0 v x ∂((∑ q ∈ S, f q : FiniteMeasure ℝ) : Measure ℝ) ≤
    (Real.toNNReal Mreal : ℝ≥0∞)
  rw [toMeasure_finset_sum S f, lintegral_finsetSum_measure]
  have hterm : ∀ q ∈ S,
      ∫⁻ x, gaussianPDF 0 v x ∂((f q : FiniteMeasure ℝ) : Measure ℝ) =
        ENNReal.ofReal ((Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
          gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - coordinate n)) := by
    intro q hq
    have hp : q.Prime := (Finset.mem_filter.mp hq).2
    have hwnn : 0 ≤ Real.log (q : ℝ) / Real.sqrt (q : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Real.sqrt_nonneg _)
    change ∫⁻ x, gaussianPDF 0 v x ∂(((Real.toNNReal (Real.log q / Real.sqrt q) : ℝ≥0) : ℝ≥0∞) •
        Measure.dirac (2 * Real.sqrt q - coordinate n)) = _
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_gaussianPDF 0 v)]
    simp only [smul_eq_mul, gaussianPDF]
    change ENNReal.ofReal (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
        ENNReal.ofReal (gaussianPDFReal 0 v (2 * Real.sqrt (q : ℝ) - coordinate n)) = _
    rw [← ENNReal.ofReal_mul hwnn]
  rw [Finset.sum_congr rfl hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · change ENNReal.ofReal _ ≤ ENNReal.ofReal Mreal
    exact ENNReal.ofReal_le_ofReal (prime_gaussian_sum_le v hv1 (coordinate n) N)
  · intro q hq
    have hp : q.Prime := (Finset.mem_filter.mp hq).2
    exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Real.sqrt_nonneg _))
      (gaussianPDFReal_nonneg 0 v _)

end

end GaussianPrimeBound

theorem OMA.solution : OMA.R_oeis_a046704_R1.H3 :=
  GaussianPrimeBound.H3_proof
