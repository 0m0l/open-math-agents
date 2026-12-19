import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of Analytic Euler-Product Absolute Convergence at `s = 2`

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1.H1`: every multiplicative integer
arithmetic function `f : ℕ → ℤ` satisfying `|f(p^k)| ≤ (k + 1) p^k` for all primes and
`|f(p^k)| ≤ (M √p)^k` for primes `p ≥ P₀` has an absolutely convergent Dirichlet series at `s = 2`.

Every finite partial sum of `|f n| / n^2` is bounded by the finite Euler product over primes up to
`N`, split at `P₁ = max P₀ (⌈2 M⌉₊ + 1)`:
- Each small prime `p < P₁` contributes at most `∑_{k ≥ 0} (k + 1) p^(-k) ≤ (1 - p⁻¹)⁻² ≤ 4`,
  bounding the small-prime product by `4 ^ P₁`.
- Each large prime `p ≥ P₁` has ratio `r = M / p^(3/2) ≤ 1/2`, contributing at most
  `1 + 2 r ≤ exp(2 M / p^(3/2))`, bounding the large-prime product by
  `exp(2 M ∑' n, (n^(3/2))⁻¹) < ∞`.
-/

namespace OMA.WeakBSDR5H1R1H1

open Finset BigOperators
open scoped Classical

private lemma geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 + 2 * r := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by
    rw [hsum]
    have : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
    linarith
  have hprod : 1 ≤ (1 - r) * (1 + 2 * r) := by nlinarith
  have hmul : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r) * (1 + 2 * r) :=
    hle1.trans hprod
  exact le_of_mul_le_mul_left hmul h1r

private lemma weighted_geom_sum_le_four {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 4 := by
  have h1q : 0 < 1 - q := by linarith
  have hdiff : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k =
      (∑ k ∈ Finset.range (N + 1), q ^ k) - ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), mul_add, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hgeom : ∑ k ∈ Finset.range (N + 1), q ^ k ≤ 2 := by
    have h := geom_sum_le_two_mul hq0 hq N
    linarith
  have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by positivity
  have hbound : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 2 := by
    rw [hdiff]
    linarith
  have h4 : 2 ≤ (1 - q) * 4 := by linarith
  exact le_of_mul_le_mul_left (hbound.trans h4) h1q

private lemma mult_prod_primePow {f : ℕ → ℤ} (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    f (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, f (p ^ e p) := by
  induction S using Finset.induction_on with
  | empty => simpa using h1
  | @insert p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ T, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hT q hq
      have hne : p ≠ q := fun heq => hpT (heq ▸ hq)
      exact ((Nat.coprime_primes hp hq').mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, hmul _ _ hcop, ih hT]

end OMA.WeakBSDR5H1R1H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1.H1 := by
  classical
  intro f h1 hmul htriv ⟨P₀, M, hM1, hhasse⟩
  let P₁ : ℕ := max P₀ (⌈2 * M⌉₊ + 1)
  have hP₁_P₀ : P₀ ≤ P₁ := le_max_left _ _
  have hP₁_M : ⌈2 * M⌉₊ + 1 ≤ P₁ := le_max_right _ _
  have hpsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hnorm_summ : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (f k : ℂ)) 2 n‖) := by
    refine summable_of_sum_le (fun n => norm_nonneg _) (c := (4 : ℝ) ^ P₁ *
      Real.exp (2 * M * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)) fun s => ?_
    let s' : Finset ℕ := s.filter (fun n => n ≠ 0)
    have hs_eq : ∑ n ∈ s, ‖LSeries.term (fun k : ℕ => (f k : ℂ)) 2 n‖ =
        ∑ n ∈ s', |(f n : ℝ)| / (n : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun n => ¬ n ≠ 0),
          ‖LSeries.term (fun k : ℕ => (f k : ℂ)) 2 n‖ = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
        subst hn0
        simp [LSeries.term_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have h2re : (2 : ℂ).re = 2 := by simp
      rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), h2re,
        Real.rpow_two]
    rw [hs_eq]
    let N : ℕ := s'.sup id + 1
    let Pset : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
    let termP (p k : ℕ) : ℝ := |(f (p ^ k) : ℝ)| / ((p : ℝ) ^ k) ^ 2
    have htermP_nn : ∀ p k, 0 ≤ termP p k := fun p k => by dsimp [termP]; positivity
    have hfactor : ∀ n ∈ s',
        n = ∏ p ∈ Pset, p ^ (n.factorization p) ∧
        (∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1)) ∧
        |(f n : ℝ)| / (n : ℝ) ^ 2 = ∏ p ∈ Pset, termP p (n.factorization p) := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hn_le : n ≤ N := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      have hsupp : n.primeFactors ⊆ Pset := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
      have hprod_eq : ∏ p ∈ Pset, p ^ (n.factorization p) = n := by
        have hpf : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hn0
        conv_rhs => rw [← hpf]
        refine (Finset.prod_subset hsupp fun p _ hp_not => ?_).symm
        have h0 : n.factorization p = 0 := by
          rw [← Nat.support_factorization] at hp_not
          exact Finsupp.notMem_support_iff.mp hp_not
        rw [h0, pow_zero]
      have hexp_lt : ∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1) := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hle1 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hpp.one_lt
        have hle2 : p ^ n.factorization p ≤ n :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
        exact Finset.mem_range.mpr (by omega)
      refine ⟨hprod_eq.symm, hexp_lt, ?_⟩
      have hf_eq : f n = ∏ p ∈ Pset, f (p ^ (n.factorization p)) := by
        conv_lhs => rw [← hprod_eq]
        exact OMA.WeakBSDR5H1R1H1.mult_prod_primePow h1 hmul Pset
          (fun p hp => (Finset.mem_filter.mp hp).2) n.factorization
      have hnum : |(f n : ℝ)| = ∏ p ∈ Pset, |(f (p ^ (n.factorization p)) : ℝ)| := by
        rw [hf_eq, Int.cast_prod, Finset.abs_prod]
      have hden : (n : ℝ) ^ 2 = ∏ p ∈ Pset, ((p : ℝ) ^ (n.factorization p)) ^ 2 := by
        conv_lhs => rw [← hprod_eq]
        rw [Nat.cast_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow]
      rw [hnum, hden, Finset.prod_div_distrib]
    have hsum_le_prod : ∑ n ∈ s', |(f n : ℝ)| / (n : ℝ) ^ 2 ≤
        ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := by
      have hprod_expand : ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k =
          ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 := by
        calc
          ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k
              = ∏ p : Pset, ∑ k : Fin (N + 1), termP p.1 k.1 := by
                  rw [← Finset.prod_coe_sort Pset]
                  refine Finset.prod_congr rfl fun p _ => ?_
                  rw [← Fin.sum_univ_eq_sum_range (fun k => termP p.1 k) (N + 1)]
          _ = ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 :=
                Fintype.prod_sum (fun (p : Pset) (k : Fin (N + 1)) => termP p.1 k.1)
      rw [hprod_expand]
      let enc : s' → (Pset → Fin (N + 1)) := fun n p =>
        ⟨n.1.factorization p.1, Finset.mem_range.mp ((hfactor n.1 n.2).2.1 p.1 p.2)⟩
      have henc_inj : Function.Injective enc := by
        intro a b hab
        apply Subtype.ext
        rw [(hfactor a.1 a.2).1, (hfactor b.1 b.2).1]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hval := congrArg (fun g : Pset → Fin (N + 1) => (g ⟨p, hp⟩).1) hab
        dsimp [enc] at hval
        rw [hval]
      let emb : s' ↪ (Pset → Fin (N + 1)) := ⟨enc, henc_inj⟩
      have hsum_s' : ∑ n ∈ s', |(f n : ℝ)| / (n : ℝ) ^ 2 =
          ∑ φ ∈ (Finset.univ : Finset s').map emb, ∏ p : Pset, termP p.1 (φ p).1 := by
        rw [Finset.sum_map, ← Finset.sum_coe_sort s']
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(hfactor n.1 n.2).2.2, ← Finset.prod_coe_sort Pset]
        rfl
      rw [hsum_s']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun φ _ _ =>
        Finset.prod_nonneg fun p _ => htermP_nn p.1 (φ p).1
    let Psmall : Finset ℕ := Pset.filter (fun p => p < P₁)
    let Plarge : Finset ℕ := Pset.filter (fun p => ¬ p < P₁)
    have hPset_split : ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k =
        (∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k) *
        (∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k) :=
      (Finset.prod_filter_mul_prod_filter_not Pset (fun p => p < P₁) _).symm
    have hsmall_le : ∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k ≤ (4 : ℝ) ^ P₁ := by
      have hfactor_le : ∀ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k ≤ 4 := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, one_div_le_one_div hp_pos (by norm_num : (0 : ℝ) < 2)]
          exact hp2
        have hsum_le : ∑ k ∈ Finset.range (N + 1), termP p k ≤
            ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [termP]
          have h1 := htriv p hpp k
          have hden_pos : 0 < ((p : ℝ) ^ k) ^ 2 := by positivity
          calc
            |(f (p ^ k) : ℝ)| / ((p : ℝ) ^ k) ^ 2
                ≤ (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) / ((p : ℝ) ^ k) ^ 2 :=
                  div_le_div_of_nonneg_right h1 hden_pos.le
            _ = ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k := by
                  rw [inv_pow, sq, mul_div_mul_right _ _ (pow_ne_zero k hp_pos.ne'),
                    div_eq_mul_inv]
        exact hsum_le.trans (OMA.WeakBSDR5H1R1H1.weighted_geom_sum_le_four (by positivity) hinv_le N)
      have hcard_le : Psmall.card ≤ P₁ := by
        have hsub : Psmall ⊆ Finset.range P₁ := fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        exact (Finset.card_le_card hsub).trans (by simp)
      calc
        ∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k
            ≤ ∏ _p ∈ Psmall, (4 : ℝ) :=
              Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hfactor_le
        _ = (4 : ℝ) ^ Psmall.card := by simp
        _ ≤ (4 : ℝ) ^ P₁ := pow_le_pow_right₀ (by norm_num) hcard_le
    have hlarge_le : ∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k ≤
        Real.exp (2 * M * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      have hfactor_le : ∀ p ∈ Plarge,
          ∑ k ∈ Finset.range (N + 1), termP p k ≤
            Real.exp (2 * M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hge⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
        have hpP₁ : P₁ ≤ p := not_lt.mp hge
        have hpP₀ : P₀ ≤ p := hP₁_P₀.trans hpP₁
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hp_2M : 2 * M ≤ (p : ℝ) := by
          have hceil : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil (2 * M)
          have hnat : (⌈2 * M⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈2 * M⌉₊ ≤ p)
          linarith
        have hsqrt1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by linarith)
        have hp32 : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_rhs => enter [1]; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]
          norm_num
        have hp32_pos : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp_pos _
        let r : ℝ := M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹
        have hr0 : 0 ≤ r := by dsimp [r]; positivity
        have hr_half : r ≤ 1 / 2 := by
          dsimp [r]
          rw [← div_eq_mul_inv, div_le_iff₀ hp32_pos, hp32]
          have hp_le : (p : ℝ) ≤ (p : ℝ) * Real.sqrt (p : ℝ) :=
            le_mul_of_one_le_right hp_pos.le hsqrt1
          linarith
        have hsum_le : ∑ k ∈ Finset.range (N + 1), termP p k ≤
            ∑ k ∈ Finset.range (N + 1), r ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [termP]
          have h1 := hhasse p hpp hpP₀ k
          have hden_pos : 0 < ((p : ℝ) ^ k) ^ 2 := by positivity
          have hratio : (M * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2 = r := by
            dsimp [r]
            rw [← div_eq_mul_inv, hp32]
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
              Real.mul_self_sqrt hp_pos.le
            rw [div_eq_div_iff (pow_ne_zero 2 hp_pos.ne')
              (mul_ne_zero hp_pos.ne' (Real.sqrt_pos.mpr hp_pos).ne')]
            linear_combination M * (p : ℝ) * hsq
          calc
            |(f (p ^ k) : ℝ)| / ((p : ℝ) ^ k) ^ 2
                ≤ (M * Real.sqrt (p : ℝ)) ^ k / ((p : ℝ) ^ k) ^ 2 :=
                  div_le_div_of_nonneg_right h1 hden_pos.le
            _ = ((M * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2) ^ k := by
                  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
            _ = r ^ k := by rw [hratio]
        have h2r : 2 * r = 2 * M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by dsimp [r]; ring
        calc
          ∑ k ∈ Finset.range (N + 1), termP p k
              ≤ ∑ k ∈ Finset.range (N + 1), r ^ k := hsum_le
          _ ≤ 1 + 2 * r := OMA.WeakBSDR5H1R1H1.geom_sum_le_two_mul hr0 hr_half N
          _ ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
          _ = Real.exp (2 * M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by rw [h2r]
      calc
        ∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k
            ≤ ∏ p ∈ Plarge, Real.exp (2 * M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
              Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hfactor_le
        _ = Real.exp (∑ p ∈ Plarge, 2 * M * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * M * ∑ p ∈ Plarge, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by rw [← Finset.mul_sum]
        _ ≤ Real.exp (2 * M * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
              exact hpsumm.sum_le_tsum Plarge fun n _ => by positivity
    calc
      ∑ n ∈ s', |(f n : ℝ)| / (n : ℝ) ^ 2
          ≤ ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := hsum_le_prod
      _ = (∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k) *
          (∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k) := hPset_split
      _ ≤ (4 : ℝ) ^ P₁ * Real.exp (2 * M * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          mul_le_mul hsmall_le hlarge_le
            (Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k)
            (by positivity)
  exact hnorm_summ.of_norm
