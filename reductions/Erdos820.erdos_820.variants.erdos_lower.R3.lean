import FormalConjectures.ErdosProblems.«820»

-- Reduction Erdos820.erdos_820.variants.erdos_lower.R3 of Erdős Problem 820 — erdos lower
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction Erdos820.erdos_820.variants.erdos_lower.R3: Prachar subset-pigeonhole construction

We formalize Prachar's 1955 combinatorial reduction for Erdős's lower bound on `H(n)`:
1. `subset_eq_of_prod_eq` and `prachar_pigeonhole`: given a set `P` of `k` odd primes and at least
   `M * T` prime-generating pairs `(S, m) ∈ P.powerset ×ˢ [1, M]`, pigeonhole selects a single
   multiplier `m₀ ∈ [1, M]` whose shifted squarefree products `m₀ * (∏ q ∈ S, q) + 1` yield at
   least `T` distinct primes `p` (by unique factorization of squarefree prime products) all
   satisfying `(p - 1) ∣ m₀ * (∏ q ∈ P, q) = n`.
2. `two_pow_lt_H_sq`: Fermat's little theorem and coprimality in `Erdos820.H_spec` force every such
   prime `p` to divide `k * H(n)`, proving `2 ^ U.card < H(n) ^ 2`.
3. `scale_comparison` and `main`: combining average prime counts across squarefree divisor
   progressions (`H1`, Page's theorem) with Chebyshev-scale odd prime supply (`H2`) yields
   `exp(n ^ (c / (log log n) ^ 2)) < H(n)` infinitely often with `c = 1 / (2 * (2 * B + 1))`.
-/

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R3

open Filter

/-- Prachar–Page average shifted-prime count across squarefree subset divisors of `P` up to
multiplier `M = ⌈exp(B * k * log k)⌉`. -/
def H1 : Prop :=
  ∀ B : ℝ, 0 < B → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ P : Finset ℕ, P.card = k → (∀ q ∈ P, q.Prime ∧ 3 ≤ q) →
      ((∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) →
      let M := Nat.ceil (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)))
      let T := Nat.ceil (Real.exp ((k : ℝ) / Real.log (k : ℝ)))
      M * T ≤ ((P.powerset ×ˢ Finset.Icc 1 M).filter
        (fun Sm => (Sm.2 * (∏ q ∈ Sm.1, q) + 1).Prime)).card

/-- Chebyshev-scale supply of `k` distinct odd primes with product at most `exp(B * k * log k)`. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∃ P : Finset ℕ, P.card = k ∧ (∀ q ∈ P, q.Prime ∧ 3 ≤ q) ∧
      ((∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.exp (B * (k : ℝ) * Real.log (k : ℝ))

lemma subset_of_prod_dvd {P S₁ S₂ : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P)
    (hdvd : (∏ q ∈ S₁, q) ∣ (∏ q ∈ S₂, q)) : S₁ ⊆ S₂ := by
  intro q hq₁
  have hq : q.Prime := hP q (hS₁ hq₁)
  have hqdvd : q ∣ ∏ x ∈ S₂, x := (Finset.dvd_prod_of_mem id hq₁).trans hdvd
  obtain ⟨x, hx₂, hqx⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdvd
  have hx : x.Prime := hP x (hS₂ hx₂)
  rwa [(Nat.prime_dvd_prime_iff_eq hq hx).mp hqx]

private lemma subset_eq_of_prod_eq {P S₁ S₂ : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P)
    (heq : (∏ q ∈ S₁, q) = (∏ q ∈ S₂, q)) : S₁ = S₂ :=
  Finset.Subset.antisymm
    (subset_of_prod_dvd hP hS₁ hS₂ (dvd_of_eq heq))
    (subset_of_prod_dvd hP hS₂ hS₁ (dvd_of_eq heq.symm))

private lemma prachar_pigeonhole {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {M T : ℕ} (hM : 1 ≤ M)
    (hcard : M * T ≤ ((P.powerset ×ˢ Finset.Icc 1 M).filter
      (fun Sm => (Sm.2 * (∏ q ∈ Sm.1, q) + 1).Prime)).card) :
    ∃ m₀ ∈ Finset.Icc 1 M, ∃ U : Finset ℕ,
      T ≤ U.card ∧ ∀ p ∈ U, p.Prime ∧ (p - 1) ∣ m₀ * (∏ q ∈ P, q) := by
  have hex_m : ∃ m₀ ∈ Finset.Icc 1 M,
      T ≤ (P.powerset.filter (fun S => (m₀ * (∏ q ∈ S, q) + 1).Prime)).card := by
    by_contra! hlt
    have hsum_eq :
        ((P.powerset ×ˢ Finset.Icc 1 M).filter
          (fun Sm => (Sm.2 * (∏ q ∈ Sm.1, q) + 1).Prime)).card =
        ∑ m ∈ Finset.Icc 1 M,
          (P.powerset.filter (fun S => (m * (∏ q ∈ S, q) + 1).Prime)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hMC : (Finset.Icc 1 M).card = M := by simp [Nat.card_Icc]
    have hne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hsum_lt :
        ∑ m ∈ Finset.Icc 1 M,
          (P.powerset.filter (fun S => (m * (∏ q ∈ S, q) + 1).Prime)).card <
        ∑ _m ∈ Finset.Icc 1 M, T :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [Finset.sum_const, hMC, smul_eq_mul, ← hsum_eq] at hsum_lt
    omega
  obtain ⟨m₀, hm₀, hT⟩ := hex_m
  have hm₀_pos : 0 < m₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm₀).1
  let F₀ := P.powerset.filter (fun S => (m₀ * (∏ q ∈ S, q) + 1).Prime)
  let f : Finset ℕ → ℕ := fun S => m₀ * (∏ q ∈ S, q) + 1
  refine ⟨m₀, hm₀, F₀.image f, ?_, ?_⟩
  · have hinj : Set.InjOn f F₀ := by
      intro S₁ hS₁ S₂ hS₂ hfeq
      have hmul : m₀ * (∏ q ∈ S₁, q) = m₀ * (∏ q ∈ S₂, q) := Nat.add_right_cancel hfeq
      have hprod : (∏ q ∈ S₁, q) = (∏ q ∈ S₂, q) := Nat.mul_left_cancel hm₀_pos hmul
      exact subset_eq_of_prod_eq hP
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hprod
    rwa [Finset.card_image_of_injOn hinj]
  · intro p hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hSP, hp_prime⟩ := Finset.mem_filter.mp hS
    exact ⟨hp_prime, Nat.mul_dvd_mul_left m₀
      (Finset.prod_dvd_prod_of_subset S P id (Finset.mem_powerset.mp hSP))⟩

private lemma two_pow_lt_H_sq {n : ℕ} (hn : 1 ≤ n) {U : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ (p - 1) ∣ n) :
    2 ^ U.card < Erdos820.H n ^ 2 := by
  obtain ⟨k, hk2, hkl, hcop⟩ := Erdos820.H_spec hn
  have hdiv : ∀ p ∈ U, p ∣ k * Erdos820.H n := by
    intro p hpU
    obtain ⟨hp, hper⟩ := hU p hpU
    by_contra hndvd
    have aux : ∀ a : ℕ, 1 ≤ a → ¬ p ∣ a → p ∣ a ^ n - 1 := by
      intro a ha1 hpa
      have hcop_ap : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hpa).symm
      have htot := Nat.ModEq.pow_totient hcop_ap
      rw [Nat.totient_prime hp] at htot
      obtain ⟨r, rfl⟩ := hper
      have hmod : a ^ ((p - 1) * r) ≡ 1 [MOD p] := by
        rw [pow_mul]
        simpa using htot.pow r
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha1)).mp hmod.symm
    have hpk : ¬ p ∣ k := fun d => hndvd (d.mul_right _)
    have hpH : ¬ p ∣ Erdos820.H n := fun d => hndvd (d.mul_left _)
    have hg : p ∣ Nat.gcd (k ^ n - 1) (Erdos820.H n ^ n - 1) :=
      Nat.dvd_gcd (aux k (by omega) hpk) (aux (Erdos820.H n) (by omega) hpH)
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hprod_dvd : (∏ p ∈ U, p) ∣ k * Erdos820.H n :=
    Finset.prod_primes_dvd (k * Erdos820.H n) (fun p hp => (hU p hp).1.prime) hdiv
  have h2_le : 2 ^ U.card ≤ ∏ p ∈ U, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (hU p hp).1.two_le
  have hprod_le : (∏ p ∈ U, p) ≤ k * Erdos820.H n :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hprod_dvd
  calc 2 ^ U.card ≤ ∏ p ∈ U, p := h2_le
    _ ≤ k * Erdos820.H n := hprod_le
    _ < Erdos820.H n ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hkl (by omega)

private lemma eight_log_le_self {k : ℕ} (hk : 256 ≤ k) :
    8 * Real.log (k : ℝ) ≤ (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  let r : ℝ := Real.sqrt (Real.sqrt (k : ℝ))
  have hr4 : r ^ 4 = (k : ℝ) := by
    dsimp [r]
    have h1 : Real.sqrt (Real.sqrt (k : ℝ)) ^ 2 = Real.sqrt (k : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc Real.sqrt (Real.sqrt (k : ℝ)) ^ 4
        = (Real.sqrt (Real.sqrt (k : ℝ)) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (k : ℝ) ^ 2 := by rw [h1]
      _ = (k : ℝ) := Real.sq_sqrt hkpos.le
  have hr_ge4 : 4 ≤ r := by
    have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk
    have h16 : (16 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [show (16 : ℝ) = Real.sqrt 256 by norm_num]
      exact Real.sqrt_le_sqrt hkR
    dsimp [r]
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt h16
  have hr_pos : 0 < r := by linarith
  have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hlogk : Real.log (k : ℝ) = 4 * Real.log r := by
    dsimp [r]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hkpos.le]
    ring
  have hr3 : 64 ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 4)]
  have h32r : 32 * r ≤ r ^ 4 := by
    have : 32 * r ≤ r ^ 3 * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
    linarith [show r ^ 3 * r = r ^ 4 by ring]
  linarith

private lemma scale_comparison {B : ℝ} (hB : 0 < B) {k n u : ℕ}
    (hk256 : 256 ≤ k) (h3pow : 3 ^ k ≤ n)
    (hn_le : (n : ℝ) ≤ 2 * (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
      Real.exp (B * (k : ℝ) * Real.log (k : ℝ))))
    (hu : Real.exp ((k : ℝ) / Real.log (k : ℝ)) ≤ (u : ℝ))
    (hH2 : ((2 ^ u : ℕ) : ℝ) < ((Erdos820.H n ^ 2 : ℕ) : ℝ)) :
    Real.exp ((n : ℝ) ^ ((1 / (2 * (2 * B + 1))) / Real.log (Real.log (n : ℝ)) ^ 2)) <
      (Erdos820.H n : ℝ) := by
  let c : ℝ := 1 / (2 * (2 * B + 1))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk256R : (256 : ℝ) ≤ k := by exact_mod_cast hk256
  have hlogk_gt1 : 1 < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    linarith [Real.exp_one_lt_d9]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hexpk_lt_n : Real.exp (k : ℝ) < (n : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexpk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    have hpow_lt : Real.exp 1 ^ k < (3 : ℝ) ^ k :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
    have h3n : (3 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h3pow
    linarith
  have hn_pos : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hexpk_lt_n
  have hk_lt_logn : (k : ℝ) < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexpk_lt_n
  have hlogk_lt_lln : Real.log (k : ℝ) < Real.log (Real.log (n : ℝ)) :=
    Real.log_lt_log hk_pos hk_lt_logn
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans hlogk_pos hlogk_lt_lln
  have hn_upper : (n : ℝ) < Real.exp ((2 * B + 1) * (k : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hkl1 : (1 : ℝ) < (k : ℝ) * Real.log (k : ℝ) := by
      have : (1 : ℝ) * 1 < (k : ℝ) * Real.log (k : ℝ) :=
        mul_lt_mul' (by linarith) hlogk_gt1 zero_le_one hk_pos
      linarith
    have hexp2 : (2 : ℝ) < Real.exp ((k : ℝ) * Real.log (k : ℝ)) :=
      lt_of_le_of_lt (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_lt_exp.mpr hkl1)
    have hcomb : 2 * (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
        Real.exp (B * (k : ℝ) * Real.log (k : ℝ))) <
        Real.exp ((2 * B + 1) * (k : ℝ) * Real.log (k : ℝ)) := by
      have hpos_e : 0 < Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
          Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) := by positivity
      calc 2 * (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
              Real.exp (B * (k : ℝ) * Real.log (k : ℝ)))
          < Real.exp ((k : ℝ) * Real.log (k : ℝ)) *
              (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
                Real.exp (B * (k : ℝ) * Real.log (k : ℝ))) :=
            mul_lt_mul_of_pos_right hexp2 hpos_e
        _ = Real.exp ((2 * B + 1) * (k : ℝ) * Real.log (k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hmono : Real.exp ((2 * B + 1) * (k : ℝ) * Real.log (k : ℝ)) <
        Real.exp ((2 * B + 1) * (k : ℝ) * Real.log (Real.log (n : ℝ))) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlogk_lt_lln (by positivity))
    linarith
  have hlogn_lt : Real.log (n : ℝ) < (2 * B + 1) * (k : ℝ) * Real.log (Real.log (n : ℝ)) :=
    (Real.log_lt_iff_lt_exp hn_pos).mpr hn_upper
  let x : ℝ := (k : ℝ) / (2 * Real.log (k : ℝ))
  have hx_ge4 : 4 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ (by positivity)]
    linarith [eight_log_le_self hk256]
  have hexp_arg_lt : Real.log (n : ℝ) * (c / Real.log (Real.log (n : ℝ)) ^ 2) < x := by
    have step1 : Real.log (n : ℝ) * (c / Real.log (Real.log (n : ℝ)) ^ 2) <
        (k : ℝ) / (2 * Real.log (Real.log (n : ℝ))) := by
      dsimp [c]
      have h2B1_ne : 2 * B + 1 ≠ 0 := by linarith
      have hlln_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hlln_pos.ne'
      have hrw1 : Real.log (n : ℝ) * (1 / (2 * (2 * B + 1)) / Real.log (Real.log (n : ℝ)) ^ 2) =
          Real.log (n : ℝ) / (2 * (2 * B + 1) * Real.log (Real.log (n : ℝ)) ^ 2) := by
        field_simp [h2B1_ne, hlln_ne]
      rw [hrw1, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hlogn_lt, hlln_pos, hB]
    have step2 : (k : ℝ) / (2 * Real.log (Real.log (n : ℝ))) < x :=
      div_lt_div_of_pos_left hk_pos (by positivity) (by linarith)
    exact lt_trans step1 step2
  let A : ℝ := (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)
  have hA_lt_expx : A < Real.exp x := by
    dsimp [A]
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_lt_exp.mpr hexp_arg_lt
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
    linarith
  have hexpx_ge5 : 5 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2A_lt_ulog2 : 2 * A < (u : ℝ) * Real.log 2 := by
    have h2x : 2 * x = (k : ℝ) / Real.log (k : ℝ) := by dsimp [x]; field_simp
    have hu' : Real.exp x * Real.exp x ≤ (u : ℝ) := by
      rwa [← Real.exp_add, ← two_mul, h2x]
    have hexpx_pos : 0 < Real.exp x := Real.exp_pos x
    nlinarith only [hA_lt_expx, hlog2_ge, hexpx_ge5, hu', hexpx_pos]
  have hexpA_sq : Real.exp A ^ 2 < (Erdos820.H n : ℝ) ^ 2 := by
    calc Real.exp A ^ 2 = Real.exp (2 * A) := by rw [sq, ← Real.exp_add, two_mul]
      _ < Real.exp ((u : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2A_lt_ulog2
      _ = (2 : ℝ) ^ u := by rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
      _ = ((2 ^ u : ℕ) : ℝ) := by norm_cast
      _ < ((Erdos820.H n ^ 2 : ℕ) : ℝ) := hH2
      _ = (Erdos820.H n : ℝ) ^ 2 := by norm_cast
  have hH_nonneg : (0 : ℝ) ≤ Erdos820.H n := Nat.cast_nonneg _
  have hexpA_pos : 0 < Real.exp A := Real.exp_pos A
  nlinarith only [hexpA_sq, hH_nonneg, hexpA_pos]

theorem main : H1 → H2 → type_of% @Erdos820.erdos_820.variants.erdos_lower := by
  intro h1 ⟨B, hB, h2⟩
  refine ⟨1 / (2 * (2 * B + 1)), by positivity, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((h1 B hB).and h2)
  let k : ℕ := max K₀ (max N 256)
  have hkK₀ : K₀ ≤ k := le_max_left _ _
  have hkN : N ≤ k := le_trans (le_max_left N 256) (le_max_right K₀ _)
  have hk256 : 256 ≤ k := le_trans (le_max_right N 256) (le_max_right K₀ _)
  obtain ⟨h1k, P, hPcard, hPodd, hPprod⟩ := hK₀ k hkK₀
  let M : ℕ := Nat.ceil (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)))
  let T : ℕ := Nat.ceil (Real.exp ((k : ℝ) / Real.log (k : ℝ)))
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hpairs : M * T ≤ ((P.powerset ×ˢ Finset.Icc 1 M).filter
      (fun Sm => (Sm.2 * (∏ q ∈ Sm.1, q) + 1).Prime)).card :=
    h1k P hPcard hPodd hPprod
  obtain ⟨m₀, hm₀, U, hTU, hU⟩ :=
    prachar_pigeonhole (fun q hq => (hPodd q hq).1) hM_pos hpairs
  let Q : ℕ := ∏ q ∈ P, q
  let n : ℕ := m₀ * Q
  have hm₀1 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀).1
  have hm₀M : m₀ ≤ M := (Finset.mem_Icc.mp hm₀).2
  have h3pow_le_Q : 3 ^ k ≤ Q := by
    rw [← hPcard, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => (hPodd q hq).2
  have h3pow_le_n : 3 ^ k ≤ n := h3pow_le_Q.trans (Nat.le_mul_of_pos_left Q hm₀1)
  have hk_lt_3pow : k < 3 ^ k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) k)
  have hn_ge_N : N ≤ n := le_trans hkN (le_of_lt (lt_of_lt_of_le hk_lt_3pow h3pow_le_n))
  have hn1 : 1 ≤ n :=
    le_trans (by omega : 1 ≤ 256) (le_trans hk256 (le_of_lt (lt_of_lt_of_le hk_lt_3pow h3pow_le_n)))
  refine ⟨n, hn_ge_N, ?_⟩
  have hm₀_le : (m₀ : ℝ) ≤ 2 * Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) := by
    have hm₀M_R : (m₀ : ℝ) ≤ M := by exact_mod_cast hm₀M
    have hceil : (M : ℝ) < Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hexp_ge1 : 1 ≤ Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith
  have hn_le : (n : ℝ) ≤ 2 * (Real.exp (B * (k : ℝ) * Real.log (k : ℝ)) *
      Real.exp (B * (k : ℝ) * Real.log (k : ℝ))) := by
    have hn_eq : (n : ℝ) = (m₀ : ℝ) * (Q : ℝ) := by exact_mod_cast rfl
    have h1' := mul_le_mul hm₀_le hPprod (Nat.cast_nonneg Q) (by positivity)
    linarith
  have hu : Real.exp ((k : ℝ) / Real.log (k : ℝ)) ≤ (U.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hTU)
  have hH2 : ((2 ^ U.card : ℕ) : ℝ) < ((Erdos820.H n ^ 2 : ℕ) : ℝ) :=
    by exact_mod_cast two_pow_lt_H_sq hn1 hU
  exact scale_comparison hB hk256 h3pow_le_n hn_le hu hH2

end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R3
