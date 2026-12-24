import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2
import Mathlib

-- Proof of step Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2.R2.H2
-- Credit: @ordinarybob

/-
Proves `OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2.H2`:
1. Explicit Mertens lower bound `log(log X) - 2 ≤ ∑_{p ≤ X, p prime} 1/p` for `X ≥ 2`.
2. Generalized Selberg upper-bound sieve with Chernoff truncation on binary quadratic forms
   `u₁^2 c₁^3 + u₂^2 c₂^3 ≤ T` divisible by a squarefree modulus `m₀`.
-/


open scoped Classical

namespace E1081Part2Reused

open Finset BigOperators Real

/- ### Section 1: Elementary harmonic, log, and Mertens inequalities -/

lemma inv_sq_sum_le_one (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have hle : ∀ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum hle
    _ ≤ 1 := by
      cases N with
      | zero => simp
      | succ M =>
        cases M with
        | zero => simp
        | succ K =>
          have htel : ∑ n ∈ Icc 2 (K + 2), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              1 - 1 / ((K + 2 : ℕ) : ℝ) := by
            clear hle
            induction K with
            | zero => norm_num
            | succ k ih =>
              rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
              push_cast
              ring
          rw [htel]
          have : (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) := by positivity
          linarith

lemma log_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    induction N with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · norm_num
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      · rw [sum_Icc_succ_top (by omega)]
        have ih' := ih (by omega)
        have hstep : Real.log (((k + 2 : ℕ) : ℝ) + 1) - Real.log ((k + 2 : ℕ) : ℝ) ≤
            1 / ((k + 2 : ℕ) : ℝ) := by
          have hkpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
          have hk1pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) + 1 := by positivity
          rw [← Real.log_div hk1pos.ne' hkpos.ne']
          have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
          have heq : (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) - 1 = 1 / ((k + 2 : ℕ) : ℝ) := by
            field_simp [hkpos.ne']; ring
          linarith
        have hcast : (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        have hcast2 : (((k + 1 + 1 + 1 : ℕ) : ℝ)) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast2, hcast]
        linarith
  have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_succ N
  linarith

lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · rw [sum_Icc_succ_top (by omega)]
      have ih' := ih (by omega)
      have hstep : 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
        rw [Real.log_div hk1.ne' hk2.ne'] at h
        have heq : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hk2.ne']
          push_cast; ring
        linarith
      linarith

lemma neg_log_one_sub_le {t : ℝ} (_ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h2 : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

lemma sub_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h2 : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : 1 / (1 + u) ≤ 1 - (u - u ^ 2) := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith
  linarith

lemma harmonic_le_euler_prod (X : ℕ) :
    ∑ n ∈ Icc 1 X, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ Nat.primesBelow (X + 1), (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  set P := Nat.primesBelow (X + 1)
  have hgeom : ∀ p ∈ P, ∑ k ∈ range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlt1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
    rw [geom_sum_eq hlt1.ne, inv_eq_one_div]
    have heq : (((1 : ℝ) / p) ^ (X + 1) - 1) / ((1 : ℝ) / p - 1) =
        (1 - ((1 : ℝ) / p) ^ (X + 1)) / (1 - (1 : ℝ) / p) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : (0 : ℝ) ≤ ((1 : ℝ) / p) ^ (X + 1) := by positivity
    linarith
  have hprod_le : ∏ p ∈ P, (∑ k ∈ range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) hgeom
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  set F := Fintype.piFinset (fun _ : P => range (X + 1))
  have hrew : (P.pi fun _ => range (X + 1)) =
      (P.pi fun _ => range (X + 1)) := rfl
  -- Map each n ∈ Icc 1 X injectively into P.pi (fun _ => range (X + 1))
  let φ : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
  have hmem : ∀ n ∈ Icc 1 X, φ n ∈ P.pi fun _ => range (X + 1) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [mem_range]
    have hn_le : n ≤ X := (mem_Icc.mp hn).2
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hpow : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hpp.one_lt
    dsimp only [φ]
    omega
  have hinj : ∀ n₁ ∈ Icc 1 X, ∀ n₂ ∈ Icc 1 X, φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 : n₁ ≠ 0 := by have := (mem_Icc.mp hn₁).1; omega
    have h2 : n₂ ≠ 0 := by have := (mem_Icc.mp hn₂).1; omega
    have hf : n₁.factorization = n₂.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun (congrFun hEq p) hp
      · have hzero : ∀ n ∈ Icc 1 X, n.factorization p = 0 := by
          intro n hn
          by_contra hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hple : p ≤ X := (Nat.le_of_dvd (mem_Icc.mp hn).1 hdvd).trans (mem_Icc.mp hn).2
          exact hp (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpp⟩)
        rw [hzero n₁ hn₁, hzero n₂ hn₂]
    exact Nat.eq_of_factorization_eq h1 h2 (fun p => congrArg (fun f => f p) hf)
  have hval : ∀ n ∈ Icc 1 X,
      ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hprod_nat : ∏ p ∈ P, p ^ (n.factorization p) = n := by
      have hsub : n.primeFactors ⊆ P := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hple : p ≤ X := (Nat.le_of_dvd (mem_Icc.mp hn).1 hdvd).trans (mem_Icc.mp hn).2
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpp⟩
      rw [← Finset.prod_subset hsub]
      · exact Nat.prod_factorization_pow_eq_self hn0
      · intro p _ hpnot
        have : n.factorization p = 0 := by
          by_contra hne
          exact hpnot (Finsupp.mem_support_iff.mpr hne)
        simp [this]
    have h1 : ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) =
        ∏ p ∈ P, ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p) := by
      dsimp only [φ]
      exact Finset.prod_attach P (fun p => ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p))
    rw [h1]
    simp_rw [one_div, inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast hprod_nat
  calc ∑ n ∈ Icc 1 X, (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ Icc 1 X, ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) :=
          sum_congr rfl (fun n hn => (hval n hn).symm)
    _ = ∑ f ∈ (Icc 1 X).image φ, ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ f ∈ P.pi fun _ => range (X + 1),
          ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
          exact hmem n hn

lemma mertens_lower (X : ℕ) (hX : 2 ≤ X) :
    Real.log (Real.log (X : ℝ)) - 2 ≤ ∑ p ∈ Nat.primesBelow (X + 1), (1 : ℝ) / (p : ℝ) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hprod_pos : 0 < ∏ p ∈ Nat.primesBelow (X + 1), (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    rw [inv_pos, sub_pos, div_lt_one (by linarith)]
    linarith
  have h1 : Real.log (Real.log (X : ℝ)) ≤
      Real.log (∏ p ∈ Nat.primesBelow (X + 1), (1 - (1 : ℝ) / (p : ℝ))⁻¹) :=
    Real.log_le_log hlogX_pos ((log_le_harmonic X (by omega)).trans (harmonic_le_euler_prod X))
  rw [Real.log_prod (fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have : 0 < 1 - (1 : ℝ) / p := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact (inv_pos.mpr this).ne')] at h1
  have h2 : ∑ p ∈ Nat.primesBelow (X + 1), Real.log ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
      ∑ p ∈ Nat.primesBelow (X + 1), ((1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / (p : ℝ)) ^ 2) := by
    refine sum_le_sum fun p hp => ?_
    rw [Real.log_inv]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    refine neg_log_one_sub_le (by positivity) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [sum_add_distrib, ← mul_sum] at h2
  have hsq : ∑ p ∈ Nat.primesBelow (X + 1), ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
    calc ∑ p ∈ Nat.primesBelow (X + 1), ((1 : ℝ) / (p : ℝ)) ^ 2
        = ∑ p ∈ Nat.primesBelow (X + 1), (1 : ℝ) / ((p : ℝ) ^ 2) := by
            refine sum_congr rfl fun p _ => by ring
      _ ≤ ∑ n ∈ Icc 2 X, (1 : ℝ) / ((n : ℝ) ^ 2) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro p hp
            have ⟨hlt, hpp⟩ := Nat.mem_primesBelow.mp hp
            exact mem_Icc.mpr ⟨hpp.two_le, Nat.lt_succ_iff.mp hlt⟩
      _ ≤ 1 := inv_sq_sum_le_one X
  linarith

/- ### Section 1: Prime-factor helpers and 2D congruence counting -/

lemma prime_dvd_prod_primes_iff {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq]
  · intro h
    exact Finset.dvd_prod_of_mem _ h

lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    Squarefree (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
    have hp : p.Prime := hs p (mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hpt]
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (ht q hq)).mpr fun heq => hpt (heq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih ht⟩

lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q).primeFactors = s := by
  have hsf := squarefree_prod_primes s hs
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩; exact (prime_dvd_prod_primes_iff hs hq).mp hdvd
  · intro hq; exact ⟨hs q hq, (prime_dvd_prod_primes_iff hs (hs q hq)).mpr hq, hsf.ne_zero⟩

lemma sum_divisors_prod_primeFactors {n : ℕ} (hn : Squarefree n) (φ : ℕ → ℝ) :
    ∑ d ∈ n.divisors, ∏ q ∈ d.primeFactors, φ q = ∏ q ∈ n.primeFactors, (1 + φ q) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun s _ => ∏ q ∈ s, q) ?_ ?_ ?_ ?_
  · intro s hs
    have hs_sub := mem_powerset.mp hs
    have hdvd : (∏ q ∈ s, q) ∣ n := by
      have h1 : (∏ q ∈ s, q) ∣ ∏ q ∈ n.primeFactors, q := by
        rw [← Finset.prod_sdiff hs_sub]; exact dvd_mul_left _ _
      exact h1.trans (Nat.prod_primeFactors_dvd n)
    exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne_zero⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hp1 : ∀ q ∈ s₁, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₁ hq)
    have hp2 : ∀ q ∈ s₂, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₂ hq)
    ext q
    by_cases hq : q.Prime
    · rw [← prime_dvd_prod_primes_iff hp1 hq, ← prime_dvd_prod_primes_iff hp2 hq, heq]
    · constructor <;> intro hm
      · exact absurd (hp1 q hm) hq
      · exact absurd (hp2 q hm) hq
  · intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hdsf : Squarefree d := hn.squarefree_of_dvd hdvd
    exact ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hn.ne_zero),
      Nat.prod_primeFactors_of_squarefree hdsf⟩
  · intro s hs
    have hp : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hq)
    rw [primeFactors_prod_primes s hp]

lemma sum_divisors_mobius {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card = if n = 1 then 1 else 0 := by
  have h1 : ∀ d : ℕ, (-1 : ℝ) ^ d.primeFactors.card = ∏ _q ∈ d.primeFactors, (-1 : ℝ) := fun d => by
    rw [Finset.prod_const]
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hn]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Nat.prod_primeFactors_of_squarefree hn
      rw [hemp, Finset.prod_empty] at this
      exact hn1 this.symm
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero hq (by norm_num)

lemma prod_primeFactors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (φ : ℕ → ℝ) :
    ∏ q ∈ (a * b).primeFactors, φ q = (∏ q ∈ a.primeFactors, φ q) * (∏ q ∈ b.primeFactors, φ q) := by
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro q hqa hqb
  have hqp := Nat.prime_of_mem_primeFactors hqa
  have hdvd : q ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa) (Nat.dvd_of_mem_primeFactors hqb)
  rw [hcop.gcd_eq_one] at hdvd
  exact hqp.ne_one (Nat.dvd_one.mp hdvd)

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_union, Nat.lcm_ne_zero ha hb, ha, hb, ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩

lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.gcd b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_inter, Nat.gcd_ne_zero_left ha, ha, hb, ne_eq, not_false_eq_true,
    and_true, Nat.dvd_gcd_iff]
  tauto

/-- Solutions `(a, b) ∈ [0, d)^2` to `d ∣ a^2 + p^3 * b^2`. -/

/- ### Section 2: Selberg sieve diagonalization and Chernoff lower bound -/

noncomputable def fS (d : ℕ) : ℝ := ∏ l ∈ d.primeFactors, ((2 * (l : ℝ) - 1) / ((l : ℝ) ^ 2))
noncomputable def gS (d : ℕ) : ℝ := ∏ l ∈ d.primeFactors, ((2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2))
noncomputable def hS (d : ℕ) : ℝ := ∏ l ∈ d.primeFactors, ((((l : ℝ) - 1) ^ 2) / (2 * (l : ℝ) - 1))
noncomputable def muS (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

lemma fS_pos {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {d : ℕ} (hdL : d.primeFactors ⊆ L) :
    0 < fS d := by
  unfold fS
  refine Finset.prod_pos fun l hl => ?_
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hL3 l (hdL hl)
  have : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  positivity

lemma gS_pos {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {d : ℕ} (hdL : d.primeFactors ⊆ L) :
    0 < gS d := by
  unfold gS
  refine Finset.prod_pos fun l hl => ?_
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hL3 l (hdL hl)
  have h1 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  positivity

lemma hS_mul_gS {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {d : ℕ} (hdL : d.primeFactors ⊆ L) :
    hS d * gS d = 1 := by
  unfold hS gS
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l hl => ?_
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hL3 l (hdL hl)
  have h1 : (2 * (l : ℝ) - 1) ≠ 0 := by linarith
  have h2 : ((l : ℝ) - 1) ≠ 0 := by linarith
  rw [div_mul_div_comm, mul_comm (((l : ℝ) - 1) ^ 2), div_self (mul_ne_zero h1 (pow_ne_zero 2 h2))]

lemma sum_divisors_hS {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {d : ℕ}
    (hsf : Squarefree d) (hdL : d.primeFactors ⊆ L) :
    ∑ e ∈ d.divisors, hS e = (fS d)⁻¹ := by
  unfold hS fS
  rw [sum_divisors_prod_primeFactors hsf, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hL3 l (hdL hl)
  have h1 : (2 * (l : ℝ) - 1) ≠ 0 := by linarith
  rw [inv_div, one_add_div h1]
  congr 1; ring

lemma sum_divisors_gS {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {d : ℕ}
    (hsf : Squarefree d) (hdL : d.primeFactors ⊆ L) :
    ∑ a ∈ d.divisors, gS a = (fS d)⁻¹ * gS d := by
  unfold gS fS
  rw [sum_divisors_prod_primeFactors hsf, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hL3 l (hdL hl)
  have h1 : (2 * (l : ℝ) - 1) ≠ 0 := by linarith
  have h2 : ((l : ℝ) - 1) ≠ 0 := by linarith
  have h3 : (l : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma fS_lcm {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (haL : a.primeFactors ⊆ L) (_hbL : b.primeFactors ⊆ L) :
    fS (a.lcm b) = fS a * fS b * (fS (a.gcd b))⁻¹ := by
  have hgL : (a.gcd b).primeFactors ⊆ L := by
    rw [primeFactors_gcd ha hb]; exact Finset.inter_subset_left.trans haL
  have hg_pos : 0 < fS (a.gcd b) := fS_pos hL3 hgL
  have hmul : fS (a.lcm b) * fS (a.gcd b) = fS a * fS b := by
    unfold fS
    rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
    exact Finset.prod_union_inter
  field_simp [hg_pos.ne']
  linarith

lemma selberg_diag_and_lam {L : Finset ℕ} (hL3 : ∀ l ∈ L, 3 ≤ l) {D : ℕ} (hD : 1 ≤ D) :
    let U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    let SD : ℝ := ∑ e ∈ U, gS e
    let lam : ℕ → ℝ := fun d => (muS d / (fS d * SD)) * ∑ e ∈ U.filter (fun e => d ∣ e), gS e
    0 < SD ∧ lam 1 = 1 ∧
    (∀ d ∈ U, |lam d| ≤ 1) ∧
    (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂) = SD⁻¹) := by
  intro U SD lam
  have h1U : 1 ∈ U := by
    simp only [U, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hD⟩, squarefree_one, by simp⟩
  have hg_pos : ∀ e ∈ U, 0 < gS e := fun e he => gS_pos hL3 (mem_filter.mp he).2.2
  have hSD_pos : 0 < SD := by
    have h1 : gS 1 ≤ SD := Finset.single_le_sum (fun e he => (hg_pos e he).le) h1U
    have hg1 : gS 1 = 1 := by simp [gS]
    linarith
  have hlam1 : lam 1 = 1 := by
    dsimp only [lam]
    have hfilt : U.filter (fun e => 1 ∣ e) = U := by ext e; simp
    rw [hfilt]
    have hmu1 : muS 1 = 1 := by simp [muS]
    have hf1 : fS 1 = 1 := by simp [fS]
    rw [hmu1, hf1, one_mul]
    change (1 / SD) * SD = 1
    field_simp [hSD_pos.ne']
  have hlam_le : ∀ d ∈ U, |lam d| ≤ 1 := by
    intro d hd
    obtain ⟨hd_icc, hd_sf, hd_sub⟩ := mem_filter.mp hd
    have hd_pos : 0 < d := (mem_Icc.mp hd_icc).1
    have hd_le : d ≤ D := (mem_Icc.mp hd_icc).2
    have hf_pos : 0 < fS d := fS_pos hL3 hd_sub
    have hsum_nn : 0 ≤ ∑ e ∈ U.filter (fun e => d ∣ e), gS e :=
      Finset.sum_nonneg fun e he => (hg_pos e (mem_filter.mp he).1).le
    have habs_mu : |muS d| = 1 := by
      unfold muS; rw [abs_pow, abs_neg, abs_one, one_pow]
    have habs_lam : |lam d| = (∑ e ∈ U.filter (fun e => d ∣ e), gS e) / (fS d * SD) := by
      dsimp only [lam]
      rw [abs_mul, abs_div, habs_mu, abs_of_pos (mul_pos hf_pos hSD_pos), abs_of_nonneg hsum_nn]
      ring
    rw [habs_lam, div_le_one (mul_pos hf_pos hSD_pos)]
    set Ud := U.filter (fun m => m ≤ D / d ∧ m.Coprime d)
    have hsum_eq : ∑ e ∈ U.filter (fun e => d ∣ e), gS e = gS d * ∑ m ∈ Ud, gS m := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmU, hm_le, hm_cop⟩ := mem_filter.mp hm
        obtain ⟨hm_icc, hm_sf, hm_sub⟩ := mem_filter.mp hmU
        have hm_pos : 0 < m := (mem_Icc.mp hm_icc).1
        rw [mem_filter, mem_filter, mem_Icc]
        refine ⟨⟨⟨Nat.mul_pos hd_pos hm_pos, ?_⟩,
          (Nat.squarefree_mul hm_cop.symm).mpr ⟨hd_sf, hm_sf⟩, ?_⟩, dvd_mul_right d m⟩
        · calc d * m ≤ d * (D / d) := Nat.mul_le_mul_left d hm_le
            _ ≤ D := Nat.mul_div_le D d
        · rw [Nat.primeFactors_mul hd_pos.ne' hm_pos.ne']
          exact Finset.union_subset hd_sub hm_sub
      · intro m₁ _ m₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hd_pos hEq
      · intro e he
        obtain ⟨heU, hdvd⟩ := mem_filter.mp he
        obtain ⟨he_icc, he_sf, he_sub⟩ := mem_filter.mp heU
        have he_le : e ≤ D := (mem_Icc.mp he_icc).2
        set m := e / d
        have hem : d * m = e := Nat.mul_div_cancel' hdvd
        have hm_sf : Squarefree m := he_sf.squarefree_of_dvd (by rw [← hem]; exact dvd_mul_left m d)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sf.ne_zero
        have hm_leD : m ≤ D := (Nat.div_le_self e d).trans he_le
        have hm_leDd : m ≤ D / d := Nat.div_le_div_right he_le
        have hm_sub : m.primeFactors ⊆ L :=
          (Nat.primeFactors_mono (by rw [← hem]; exact dvd_mul_left m d) he_sf.ne_zero).trans he_sub
        have hm_copd : m.Coprime d := by
          rw [← hem] at he_sf; exact ((Nat.squarefree_mul_iff.mp he_sf).1).symm
        exact ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_leD⟩,
          hm_sf, hm_sub⟩, hm_leDd, hm_copd⟩, hem⟩
      · intro m hm
        obtain ⟨hmU, _, hm_cop⟩ := mem_filter.mp hm
        have hm_pos : 0 < m := (mem_Icc.mp (mem_filter.mp hmU).1).1
        exact (prod_primeFactors_mul_coprime hd_pos.ne' hm_pos.ne' hm_cop.symm _).symm
    have hprod_le : (∑ a ∈ d.divisors, gS a) * (∑ m ∈ Ud, gS m) ≤ SD := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hinj : Set.InjOn (fun am : ℕ × ℕ => am.1 * am.2) ↑(d.divisors ×ˢ Ud) := by
        intro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ hEq
        dsimp only at hEq
        rw [mem_coe, mem_product, Nat.mem_divisors] at h₁ h₂
        have hm1_cop : m₁.Coprime d := (mem_filter.mp h₁.2).2.2
        have hm2_cop : m₂.Coprime d := (mem_filter.mp h₂.2).2.2
        have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 hd_pos
        have ha_eq : a₁ = a₂ := by
          have hg1 : (a₁ * m₁).gcd d = a₁ := by
            rw [hm1_cop.gcd_mul_right_cancel a₁, Nat.gcd_eq_left h₁.1.1]
          have hg2 : (a₂ * m₂).gcd d = a₂ := by
            rw [hm2_cop.gcd_mul_right_cancel a₂, Nat.gcd_eq_left h₂.1.1]
          rw [← hg1, hEq, hg2]
        subst ha_eq
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha1_pos hEq)
      have hsub : (d.divisors ×ˢ Ud).image (fun am : ℕ × ℕ => am.1 * am.2) ⊆ U := by
        intro x hx
        obtain ⟨⟨a, m⟩, ham, rfl⟩ := mem_image.mp hx
        rw [mem_product, Nat.mem_divisors] at ham
        obtain ⟨⟨ha_dvd, _⟩, hmUd⟩ := ham
        obtain ⟨hmU, hm_le, hm_copd⟩ := mem_filter.mp hmUd
        obtain ⟨hm_icc, hm_sf, hm_sub⟩ := mem_filter.mp hmU
        have ha_sf : Squarefree a := hd_sf.squarefree_of_dvd ha_dvd
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have ha_le : a ≤ d := Nat.le_of_dvd hd_pos ha_dvd
        have ha_sub : a.primeFactors ⊆ L := (Nat.primeFactors_mono ha_dvd hd_pos.ne').trans hd_sub
        have ha_copm : a.Coprime m := hm_copd.symm.coprime_dvd_left ha_dvd
        have hm_pos : 0 < m := (mem_Icc.mp hm_icc).1
        rw [mem_filter, mem_Icc]
        refine ⟨⟨Nat.mul_pos ha_pos hm_pos, ?_⟩,
          (Nat.squarefree_mul ha_copm).mpr ⟨ha_sf, hm_sf⟩, ?_⟩
        · calc a * m ≤ d * (D / d) := Nat.mul_le_mul ha_le hm_le
            _ ≤ D := Nat.mul_div_le D d
        · rw [Nat.primeFactors_mul ha_pos.ne' hm_pos.ne']
          exact Finset.union_subset ha_sub hm_sub
      have hsum_img : ∑ am ∈ d.divisors ×ˢ Ud, gS am.1 * gS am.2 =
          ∑ x ∈ (d.divisors ×ˢ Ud).image (fun am : ℕ × ℕ => am.1 * am.2), gS x := by
        rw [Finset.sum_image hinj]
        refine sum_congr rfl fun ⟨a, m⟩ ham => ?_
        rw [mem_product, Nat.mem_divisors] at ham
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham.1.1 hd_pos
        have hm_pos : 0 < m := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ham.2).1).1).1
        have ha_copm : a.Coprime m := (mem_filter.mp ham.2).2.2.symm.coprime_dvd_left ham.1.1
        exact (prod_primeFactors_mul_coprime ha_pos.ne' hm_pos.ne' ha_copm _).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => (hg_pos x hx).le
    rw [sum_divisors_gS hL3 hd_sf hd_sub] at hprod_le
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hprod_le hf_pos.le
    have hcancel : fS d * ((fS d)⁻¹ * gS d * ∑ m ∈ Ud, gS m) = gS d * ∑ m ∈ Ud, gS m := by
      field_simp [hf_pos.ne']
    linarith
  have hdiag : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂) = SD⁻¹ := by
    have hye : ∀ e ∈ U, ∑ d ∈ U.filter (fun d => e ∣ d), lam d * fS d = muS e * gS e / SD := by
      intro e he
      obtain ⟨he_icc, he_sf, he_sub⟩ := mem_filter.mp he
      have he_pos : 0 < e := (mem_Icc.mp he_icc).1
      have hrew : ∀ d ∈ U.filter (fun d => e ∣ d),
          lam d * fS d = (muS d / SD) * ∑ k ∈ U.filter (fun k => d ∣ k), gS k := by
        intro d hd
        have hd_sub := (mem_filter.mp (mem_filter.mp hd).1).2.2
        have hf_ne : fS d ≠ 0 := (fS_pos hL3 hd_sub).ne'
        dsimp only [lam]
        field_simp [hf_ne, hSD_pos.ne']
      rw [sum_congr rfl hrew]
      calc ∑ d ∈ U.filter (fun d => e ∣ d), (muS d / SD) * ∑ k ∈ U.filter (fun k => d ∣ k), gS k
          = ∑ d ∈ U.filter (fun d => e ∣ d), ∑ k ∈ U, if d ∣ k then (muS d / SD) * gS k else 0 := by
              refine sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
        _ = ∑ k ∈ U, ∑ d ∈ U.filter (fun d => e ∣ d), if d ∣ k then (muS d / SD) * gS k else 0 :=
              Finset.sum_comm
        _ = ∑ k ∈ U, (if k = e then muS e * gS e / SD else 0) := by
              refine sum_congr rfl fun k hk => ?_
              obtain ⟨hk_icc, hk_sf, hk_sub⟩ := mem_filter.mp hk
              have hk_pos : 0 < k := (mem_Icc.mp hk_icc).1
              have hk_le : k ≤ D := (mem_Icc.mp hk_icc).2
              by_cases hek : e ∣ k
              · set q := k / e
                have hkq : e * q = k := Nat.mul_div_cancel' hek
                have hq_sf : Squarefree q := hk_sf.squarefree_of_dvd (by rw [← hkq]; exact dvd_mul_left q e)
                have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sf.ne_zero
                have heq_cop : e.Coprime q := by
                  rw [← hkq] at hk_sf; exact (Nat.squarefree_mul_iff.mp hk_sf).1
                have hinner : (∑ d ∈ U.filter (fun d => e ∣ d),
                    if d ∣ k then (muS d / SD) * gS k else 0) =
                    (muS e * gS k / SD) * ∑ r ∈ q.divisors, muS r := by
                  rw [← Finset.sum_filter, Finset.mul_sum]
                  symm
                  refine Finset.sum_bij (fun r _ => e * r) ?_ ?_ ?_ ?_
                  · intro r hr
                    obtain ⟨hrq, _⟩ := Nat.mem_divisors.mp hr
                    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrq hq_pos
                    have herdvd : e * r ∣ k := by rw [← hkq]; exact mul_dvd_mul_left e hrq
                    have her_sf : Squarefree (e * r) := hk_sf.squarefree_of_dvd herdvd
                    have her_sub : (e * r).primeFactors ⊆ L :=
                      (Nat.primeFactors_mono herdvd hk_sf.ne_zero).trans hk_sub
                    have her_le : e * r ≤ D := (Nat.le_of_dvd hk_pos herdvd).trans hk_le
                    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
                      ⟨mem_Icc.mpr ⟨Nat.mul_pos he_pos hr_pos, her_le⟩, her_sf, her_sub⟩,
                      dvd_mul_right e r⟩, herdvd⟩
                  · intro r₁ _ r₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left he_pos hEq
                  · intro d hd
                    obtain ⟨hd1, hdk⟩ := mem_filter.mp hd
                    obtain ⟨_, hed⟩ := mem_filter.mp hd1
                    refine ⟨d / e, Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩, Nat.mul_div_cancel' hed⟩
                    have hmul : e * (d / e) ∣ e * q := by rwa [Nat.mul_div_cancel' hed, hkq]
                    exact (Nat.mul_dvd_mul_iff_left he_pos).mp hmul
                  · intro r hr
                    obtain ⟨hrq, _⟩ := Nat.mem_divisors.mp hr
                    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrq hq_pos
                    have her_cop : e.Coprime r := heq_cop.coprime_dvd_right hrq
                    have hmu_mul : muS (e * r) = muS e * muS r := by
                      unfold muS
                      have h1 : (e * r).primeFactors = e.primeFactors ∪ r.primeFactors :=
                        Nat.primeFactors_mul he_pos.ne' hr_pos.ne'
                      have hdisj : Disjoint e.primeFactors r.primeFactors := by
                        rw [Finset.disjoint_left]
                        intro p hpe hpr
                        have hpp := Nat.prime_of_mem_primeFactors hpe
                        have : p ∣ e.gcd r := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpe) (Nat.dvd_of_mem_primeFactors hpr)
                        rw [her_cop.gcd_eq_one] at this
                        exact hpp.ne_one (Nat.dvd_one.mp this)
                      rw [h1, Finset.card_union_of_disjoint hdisj, pow_add]
                    rw [hmu_mul]; ring
                rw [hinner]
                have hmob := sum_divisors_mobius hq_sf
                change ∑ r ∈ q.divisors, muS r = if q = 1 then 1 else 0 at hmob
                rw [hmob]
                by_cases hke : k = e
                · subst hke
                  have hq1 : q = 1 := Nat.div_self he_pos
                  rw [if_pos rfl, if_pos hq1, mul_one]
                · have hqne1 : q ≠ 1 := by
                    intro hq1; rw [hq1, mul_one] at hkq; exact hke hkq.symm
                  rw [if_neg hke, if_neg hqne1, mul_zero]
              · have hke : k ≠ e := fun h => hek (h ▸ dvd_rfl)
                rw [if_neg hke]
                refine Finset.sum_eq_zero fun d hd => ?_
                have hed : e ∣ d := (mem_filter.mp hd).2
                rw [if_neg fun hdk => hek (hed.trans hdk)]
        _ = muS e * gS e / SD := by simp [he]
    calc ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂)
        = ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * (fS d₁ * fS d₂ * ∑ e ∈ (d₁.gcd d₂).divisors, hS e) := by
            refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
            have hd1_sf := (mem_filter.mp hd₁).2.1
            have hd1_sub := (mem_filter.mp hd₁).2.2
            have hd2_sf := (mem_filter.mp hd₂).2.1
            have hd2_sub := (mem_filter.mp hd₂).2.2
            have hg_sf : Squarefree (d₁.gcd d₂) := hd1_sf.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
            have hg_sub : (d₁.gcd d₂).primeFactors ⊆ L :=
              (Nat.primeFactors_mono (Nat.gcd_dvd_left d₁ d₂) hd1_sf.ne_zero).trans hd1_sub
            rw [fS_lcm hL3 hd1_sf.ne_zero hd2_sf.ne_zero hd1_sub hd2_sub, sum_divisors_hS hL3 hg_sf hg_sub]
      _ = ∑ d₁ ∈ U, ∑ d₂ ∈ U, ∑ e ∈ U,
            if e ∣ d₁ ∧ e ∣ d₂ then hS e * (lam d₁ * fS d₁) * (lam d₂ * fS d₂) else 0 := by
            refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
            obtain ⟨hd1_icc, hd1_sf, hd1_sub⟩ := mem_filter.mp hd₁
            have hd1_pos : 0 < d₁ := (mem_Icc.mp hd1_icc).1
            have hd1_le : d₁ ≤ D := (mem_Icc.mp hd1_icc).2
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
            have hfilt_eq : U.filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (d₁.gcd d₂).divisors := by
              ext e
              rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
              constructor
              · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hd1_sf.ne_zero⟩
              · rintro ⟨⟨h1, h2⟩, _⟩
                refine ⟨mem_filter.mpr ⟨mem_Icc.mpr
                  ⟨Nat.pos_of_dvd_of_pos h1 hd1_pos, (Nat.le_of_dvd hd1_pos h1).trans hd1_le⟩,
                  hd1_sf.squarefree_of_dvd h1,
                  (Nat.primeFactors_mono h1 hd1_sf.ne_zero).trans hd1_sub⟩, h1, h2⟩
            rw [hfilt_eq]
            refine sum_congr rfl fun e _ => by ring
      _ = ∑ e ∈ U, hS e * (∑ d ∈ U.filter (fun d => e ∣ d), lam d * fS d) ^ 2 := by
            trans ∑ d₁ ∈ U, ∑ e ∈ U, ∑ d₂ ∈ U,
                if e ∣ d₁ ∧ e ∣ d₂ then hS e * (lam d₁ * fS d₁) * (lam d₂ * fS d₂) else 0
            · refine sum_congr rfl fun d₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine sum_congr rfl fun e _ => ?_
              have hsq : hS e * (∑ d ∈ U.filter (fun d => e ∣ d), lam d * fS d) ^ 2 =
                  ∑ d₁ ∈ U.filter (fun d => e ∣ d), ∑ d₂ ∈ U.filter (fun d => e ∣ d),
                    hS e * (lam d₁ * fS d₁) * (lam d₂ * fS d₂) := by
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine sum_congr rfl fun d₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine sum_congr rfl fun d₂ _ => by ring
              rw [hsq]
              conv_rhs => rw [Finset.sum_filter]
              refine sum_congr rfl fun d₁ _ => ?_
              by_cases h1 : e ∣ d₁
              · rw [if_pos h1]
                conv_rhs => rw [Finset.sum_filter]
                refine sum_congr rfl fun d₂ _ => ?_
                by_cases h2 : e ∣ d₂ <;> simp [h1, h2]
              · rw [if_neg h1]
                exact Finset.sum_eq_zero fun d₂ _ => by simp [h1]
      _ = ∑ e ∈ U, gS e / SD ^ 2 := by
            refine sum_congr rfl fun e he => ?_
            rw [hye e he]
            have hmu2 : muS e ^ 2 = 1 := by
              unfold muS; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
            have hhg := hS_mul_gS hL3 (mem_filter.mp he).2.2
            have hcalc : hS e * (muS e * gS e / SD) ^ 2 =
                (hS e * gS e) * (muS e ^ 2) * gS e / SD ^ 2 := by ring
            rw [hcalc, hhg, hmu2, one_mul, one_mul]
      _ = SD⁻¹ := by
            rw [← Finset.sum_div]
            change SD / SD ^ 2 = SD⁻¹
            field_simp [hSD_pos.ne']
  exact ⟨hSD_pos, hlam1, hlam_le, hdiag⟩

/-- Chernoff tail lower bound on `SD = ∑_{e ∈ U} gS e`:
if every `l ∈ L` satisfies `l ≤ z0` and `z0 ^ M ≤ D`, then
`∏_{l ∈ L} (1 + gS l) - 2^(-M) * ∏_{l ∈ L} (1 + 2 * gS l) ≤ ∑_{e ∈ U} gS e`. -/
lemma selberg_SD_chernoff_lower {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l) {z0 M D : ℕ} (hz0 : 1 ≤ z0)
    (hLz : ∀ l ∈ L, l ≤ z0) (hzMD : z0 ^ M ≤ D) :
    let U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    (∏ l ∈ L, (1 + (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2))) -
      ((1 : ℝ) / 2) ^ M * (∏ l ∈ L, (1 + 2 * ((2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2)))) ≤
      ∑ e ∈ U, gS e := by
  intro U
  let φ : ℕ → ℝ := fun l => (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2)
  have hφ_nn : ∀ l ∈ L, 0 ≤ φ l := by
    intro l hl
    have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast (hL l hl).2
    dsimp only [φ]
    have : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
    positivity
  have h1 : ∏ l ∈ L, (1 + φ l) =
      (∑ T ∈ L.powerset.filter (fun T => T.card ≤ M), ∏ l ∈ T, φ l) +
      (∑ T ∈ L.powerset.filter (fun T => M < T.card), ∏ l ∈ T, φ l) := by
    rw [Finset.prod_one_add]
    have h := Finset.sum_filter_add_sum_filter_not L.powerset (fun T => T.card ≤ M) (fun T => ∏ l ∈ T, φ l)
    have heq : L.powerset.filter (fun T => ¬ T.card ≤ M) = L.powerset.filter (fun T => M < T.card) := by
      ext T; simp only [mem_filter, not_le]
    rw [heq] at h
    exact h.symm
  have htail : ∑ T ∈ L.powerset.filter (fun T => M < T.card), ∏ l ∈ T, φ l ≤
      ((1 : ℝ) / 2) ^ M * ∏ l ∈ L, (1 + 2 * φ l) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    calc ∑ T ∈ L.powerset.filter (fun T => M < T.card), ∏ l ∈ T, φ l
        ≤ ∑ T ∈ L.powerset.filter (fun T => M < T.card),
            ((1 : ℝ) / 2) ^ M * ∏ l ∈ T, (2 * φ l) := by
          refine sum_le_sum fun T hT => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          have hTM : M < T.card := (mem_filter.mp hT).2
          have hpow : (1 : ℝ) ≤ ((1 : ℝ) / 2) ^ M * (2 : ℝ) ^ T.card := by
            have h1 : ((1 : ℝ) / 2) ^ M * (2 : ℝ) ^ M = 1 := by
              rw [← mul_pow]; norm_num
            have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ T.card :=
              pow_le_pow_right₀ (by norm_num) hTM.le
            have h3 : ((1 : ℝ) / 2) ^ M * (2 : ℝ) ^ M ≤ ((1 : ℝ) / 2) ^ M * (2 : ℝ) ^ T.card :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          have hprod_nn : 0 ≤ ∏ l ∈ T, φ l :=
            Finset.prod_nonneg fun l hl => hφ_nn l (mem_powerset.mp (mem_filter.mp hT).1 hl)
          have := mul_le_mul_of_nonneg_right hpow hprod_nn
          linarith [one_mul (∏ l ∈ T, φ l)]
      _ ≤ ∑ T ∈ L.powerset, ((1 : ℝ) / 2) ^ M * ∏ l ∈ T, (2 * φ l) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro T hT _
          exact mul_nonneg (by positivity)
            (Finset.prod_nonneg fun l hl => mul_nonneg (by norm_num) (hφ_nn l (mem_powerset.mp hT hl)))
  -- Embed small subsets T (|T| ≤ M) injectively into U via T ↦ ∏ l ∈ T, l
  have hmain : ∑ T ∈ L.powerset.filter (fun T => T.card ≤ M), ∏ l ∈ T, φ l ≤ ∑ e ∈ U, gS e := by
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ l ∈ T, l) ↑(L.powerset.filter (fun T => T.card ≤ M)) := by
      intro T₁ h₁ T₂ h₂ hEq
      dsimp only at hEq
      have h1 : ∀ l ∈ T₁, l.Prime := fun l hl => (hL l (mem_powerset.mp (mem_filter.mp h₁).1 hl)).1
      have h2 : ∀ l ∈ T₂, l.Prime := fun l hl => (hL l (mem_powerset.mp (mem_filter.mp h₂).1 hl)).1
      ext l
      by_cases hl : l.Prime
      · rw [← prime_dvd_prod_primes_iff h1 hl, ← prime_dvd_prod_primes_iff h2 hl, hEq]
      · constructor <;> intro hm
        · exact absurd (h1 l hm) hl
        · exact absurd (h2 l hm) hl
    have hsub : (L.powerset.filter (fun T => T.card ≤ M)).image (fun T => ∏ l ∈ T, l) ⊆ U := by
      intro e he
      obtain ⟨T, hT, rfl⟩ := mem_image.mp he
      have hTL : T ⊆ L := mem_powerset.mp (mem_filter.mp hT).1
      have hTM : T.card ≤ M := (mem_filter.mp hT).2
      have hTp : ∀ l ∈ T, l.Prime := fun l hl => (hL l (hTL hl)).1
      have hpos : 1 ≤ ∏ l ∈ T, l := Finset.one_le_prod' fun l hl => (hTp l hl).pos
      have hleD : ∏ l ∈ T, l ≤ D := by
        have h1 : ∏ l ∈ T, l ≤ ∏ _l ∈ T, z0 := Finset.prod_le_prod' fun l hl => hLz l (hTL hl)
        rw [Finset.prod_const] at h1
        exact h1.trans ((Nat.pow_le_pow_right hz0 hTM).trans hzMD)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hleD⟩, squarefree_prod_primes T hTp,
        by rw [primeFactors_prod_primes T hTp]; exact hTL⟩
    have hrew : ∑ T ∈ L.powerset.filter (fun T => T.card ≤ M), ∏ l ∈ T, φ l =
        ∑ e ∈ (L.powerset.filter (fun T => T.card ≤ M)).image (fun T => ∏ l ∈ T, l), gS e := by
      rw [Finset.sum_image hinj]
      refine sum_congr rfl fun T hT => ?_
      have hTp : ∀ l ∈ T, l.Prime := fun l hl => (hL l (mem_powerset.mp (mem_filter.mp hT).1 hl)).1
      unfold gS
      rw [primeFactors_prod_primes T hTp]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ =>
      (gS_pos (fun l hl => (hL l hl).2) (mem_filter.mp he).2.2).le
  linarith


end E1081Part2Reused


open scoped Classical

namespace E1081Part2

open Real Finset Set MeasureTheory

/- ### 1. 2D Lattice Point Asymptotic in Ellipse `a^2 + p^3 b^2 ≤ T` -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def det2 (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma det2_sq_add_inner_sq (u v : E2) :
    det2 u v ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [hu, hv, det2]; ring

private lemma abs_det2_le (u v : E2) : |det2 u v| ≤ ‖u‖ * ‖v‖ := by
  have h := det2_sq_add_inner_sq u v
  have hsq : det2 u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (det2 u v ^ 2) ≤ Real.sqrt ((‖u‖ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖u‖ * ‖v‖ := Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private lemma det2_linear_comb (v₁ v₂ : E2) (a₁ b₁ a₂ b₂ : ℝ) :
    det2 (a₁ • v₁ + b₁ • v₂) (a₂ • v₁ + b₂ • v₂) = (a₁ * b₂ - b₁ * a₂) * det2 v₁ v₂ := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private def basisLin (v₁ v₂ : E2) : E2 →ₗ[ℝ] E2 :=
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  e.toLinearMap.comp ((Matrix.toLin' (Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]])).comp e.symm.toLinearMap)

private lemma basisLin_apply (v₁ v₂ x : E2) :
    basisLin v₁ v₂ x = x 0 • v₁ + x 1 • v₂ := by
  ext i
  fin_cases i
  · change Matrix.mulVec (Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]) (WithLp.ofLp x) 0 =
        x 0 * v₁ 0 + x 1 * v₂ 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · change Matrix.mulVec (Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]) (WithLp.ofLp x) 1 =
        x 0 * v₁ 1 + x 1 * v₂ 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma det_basisLin (v₁ v₂ : E2) : LinearMap.det (basisLin v₁ v₂) = det2 v₁ v₂ := by
  unfold basisLin
  dsimp only
  rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [det2]; ring

private def unitBox : Set E2 := {x : E2 | x 0 ∈ Ico (0 : ℝ) 1 ∧ x 1 ∈ Ico (0 : ℝ) 1}

private lemma measurableSet_unitBox : MeasurableSet unitBox := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hpre : unitBox = e ⁻¹' (Set.univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
    ext x
    simp only [unitBox, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two]
    rfl
  rw [hpre]
  exact e.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

private lemma volume_unitBox : volume unitBox = 1 := by
  have hmp := PiLp.volume_preserving_toLp (ι := Fin 2)
  have hpre : WithLp.toLp 2 ⁻¹' unitBox = Set.univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1 := by
    ext x
    simp only [unitBox, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two]
    rfl
  have hvol := hmp.measure_preimage measurableSet_unitBox.nullMeasurableSet
  rw [hpre, MeasureTheory.volume_pi, Measure.pi_pi] at hvol
  simpa [Real.volume_Ico] using hvol.symm

private lemma volume_basisLin_unitBox (v₁ v₂ : E2) :
    volume (basisLin v₁ v₂ '' unitBox) = ENNReal.ofReal |det2 v₁ v₂| := by
  rw [Measure.addHaar_image_linearMap, det_basisLin, volume_unitBox, mul_one]

private lemma basisLin_injective {v₁ v₂ : E2} (hdet : det2 v₁ v₂ ≠ 0) :
    Function.Injective (basisLin v₁ v₂) := by
  intro x y hxy
  have hsub : basisLin v₁ v₂ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [basisLin_apply] at hsub
  have h0 : (x - y) 0 * v₁ 0 + (x - y) 1 * v₂ 0 = 0 := by
    have := congrArg (fun z : E2 => z 0) hsub
    simpa [PiLp.add_apply, PiLp.smul_apply] using this
  have h1 : (x - y) 0 * v₁ 1 + (x - y) 1 * v₂ 1 = 0 := by
    have := congrArg (fun z : E2 => z 1) hsub
    simpa [PiLp.add_apply, PiLp.smul_apply] using this
  have hx0 : (x - y) 0 = 0 := by
    have : det2 v₁ v₂ * (x - y) 0 = 0 := by unfold det2; linear_combination v₂ 1 * h0 - v₂ 0 * h1
    exact (mul_eq_zero.mp this).resolve_left hdet
  have hx1 : (x - y) 1 = 0 := by
    have : det2 v₁ v₂ * (x - y) 1 = 0 := by unfold det2; linear_combination -v₁ 1 * h0 + v₁ 0 * h1
    exact (mul_eq_zero.mp this).resolve_left hdet
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hx0
  · exact sub_eq_zero.mp hx1

private lemma basisLin_surjective {v₁ v₂ : E2} (hdet : det2 v₁ v₂ ≠ 0) :
    Function.Surjective (basisLin v₁ v₂) := by
  intro z
  let x : E2 := WithLp.toLp 2 ![(z 0 * v₂ 1 - z 1 * v₂ 0) / det2 v₁ v₂,
                                 (v₁ 0 * z 1 - v₁ 1 * z 0) / det2 v₁ v₂]
  refine ⟨x, ?_⟩
  rw [basisLin_apply]
  ext i
  fin_cases i
  · change x 0 * v₁ 0 + x 1 * v₂ 0 = z 0
    have hx0 : x 0 = (z 0 * v₂ 1 - z 1 * v₂ 0) / det2 v₁ v₂ := rfl
    have hx1 : x 1 = (v₁ 0 * z 1 - v₁ 1 * z 0) / det2 v₁ v₂ := rfl
    rw [hx0, hx1]
    have h : det2 v₁ v₂ ≠ 0 := hdet
    unfold det2 at h ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  · change x 0 * v₁ 1 + x 1 * v₂ 1 = z 1
    have hx0 : x 0 = (z 0 * v₂ 1 - z 1 * v₂ 0) / det2 v₁ v₂ := rfl
    have hx1 : x 1 = (v₁ 0 * z 1 - v₁ 1 * z 0) / det2 v₁ v₂ := rfl
    rw [hx0, hx1]
    have h : det2 v₁ v₂ ≠ 0 := hdet
    unfold det2 at h ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring

/-- Lagrange-reduced basis for a 2D integer lattice spanned by `W₁, W₂ ∈ E2`
with positive determinant `Δ = det2 W₁ W₂ > 0` and shortest nonzero vector length `≥ λ0`. -/
private lemma exists_lagrange_reduced_basis {W₁ W₂ : E2} (hdet : 0 < det2 W₁ W₂)
    {lam0 : ℝ} (hlam : ∀ a b : ℤ, (a, b) ≠ (0, 0) → lam0 ≤ ‖(a : ℝ) • W₁ + (b : ℝ) • W₂‖ ^ 2) :
    ∃ (a₁ b₁ a₂ b₂ : ℤ),
      a₁ * b₂ - b₁ * a₂ = 1 ∧
      let v₁ : E2 := (a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂
      let v₂ : E2 := (a₂ : ℝ) • W₁ + (b₂ : ℝ) • W₂
      det2 v₁ v₂ = det2 W₁ W₂ ∧
      lam0 ≤ ‖v₁‖ ^ 2 ∧
      ‖v₁‖ ≤ ‖v₂‖ ∧
      |v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2 := by
  -- Every (a, b) ∈ ℤ² with ‖a W₁ + b W₂‖ ≤ ‖W₁‖ has bounded |a|, |b|
  have hW1_pos : 0 < ‖W₁‖ := by
    by_contra h0
    have hW1_0 : W₁ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hW1_0] at hdet; simp [det2] at hdet
  have hW2_pos : 0 < ‖W₂‖ := by
    by_contra h0
    have hW2_0 : W₂ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hW2_0] at hdet; simp [det2] at hdet
  set B : ℤ := ⌈‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂⌉ + 1
  have hB_pos : 1 ≤ B := by
    have : (0 : ℝ) ≤ ‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂ := by positivity
    have h1 : (0 : ℤ) ≤ ⌈‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂⌉ := Int.ceil_nonneg this
    omega
  set cand : Finset (ℤ × ℤ) :=
    (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun ab =>
      ab ≠ (0, 0) ∧ ‖(ab.1 : ℝ) • W₁ + (ab.2 : ℝ) • W₂‖ ≤ ‖W₁‖
  have h10_mem : (1, 0) ∈ cand := by
    simp only [cand, mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by decide, ?_⟩
    simp
  have hcand_ne : cand.Nonempty := ⟨(1, 0), h10_mem⟩
  obtain ⟨⟨a₁, b₁⟩, hab1_mem, hab1_min⟩ :=
    cand.exists_min_image (fun ab => ‖(ab.1 : ℝ) • W₁ + (ab.2 : ℝ) • W₂‖) hcand_ne
  have hab1_ne : (a₁, b₁) ≠ (0, 0) := (mem_filter.mp hab1_mem).2.1
  have hab1_leW1 : ‖(a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂‖ ≤ ‖W₁‖ := (mem_filter.mp hab1_mem).2.2
  -- Show (a₁, b₁) minimizes ‖a W₁ + b W₂‖ over ALL nonzero (a, b) ∈ ℤ²
  have hmin_all : ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      ‖(a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂‖ ≤ ‖(a : ℝ) • W₁ + (b : ℝ) • W₂‖ := by
    intro a b hab
    by_cases hle : ‖(a : ℝ) • W₁ + (b : ℝ) • W₂‖ ≤ ‖W₁‖
    · have hmem : (a, b) ∈ cand := by
        simp only [cand, mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, hab, hle⟩
        · have hd1 : |(a : ℝ)| * det2 W₁ W₂ ≤ ‖(a : ℝ) • W₁ + (b : ℝ) • W₂‖ * ‖W₂‖ := by
            have heq : det2 ((a : ℝ) • W₁ + (b : ℝ) • W₂) W₂ = (a : ℝ) * det2 W₁ W₂ := by
              have := det2_linear_comb W₁ W₂ a b 0 1; simp at this; exact this
            have h1 := abs_det2_le ((a : ℝ) • W₁ + (b : ℝ) • W₂) W₂
            rw [heq, abs_mul, abs_of_pos hdet] at h1; exact h1
          have ha_bd : |(a : ℝ)| ≤ ‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂ := by
            rw [le_div_iff₀ hdet]; nlinarith [norm_nonneg W₁, norm_nonneg W₂]
          have hceil : |(a : ℝ)| ≤ (B : ℝ) := by
            have h1 := Int.le_ceil (‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂)
            have h2 : (⌈‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂⌉ : ℝ) + 1 = (B : ℝ) := by simp [B]
            linarith
          have habs : -B ≤ a ∧ a ≤ B := by
            have h1 := abs_le.mp hceil
            exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          exact habs
        · have hd2 : |(b : ℝ)| * det2 W₁ W₂ ≤ ‖W₁‖ * ‖(a : ℝ) • W₁ + (b : ℝ) • W₂‖ := by
            have heq : det2 W₁ ((a : ℝ) • W₁ + (b : ℝ) • W₂) = (b : ℝ) * det2 W₁ W₂ := by
              have := det2_linear_comb W₁ W₂ 1 0 a b; simp at this; exact this
            have h1 := abs_det2_le W₁ ((a : ℝ) • W₁ + (b : ℝ) • W₂)
            rw [heq, abs_mul, abs_of_pos hdet] at h1; exact h1
          have hb_bd : |(b : ℝ)| ≤ ‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂ := by
            rw [le_div_iff₀ hdet]; nlinarith [norm_nonneg W₁, norm_nonneg W₂]
          have hceil : |(b : ℝ)| ≤ (B : ℝ) := by
            have h1 := Int.le_ceil (‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂)
            have h2 : (⌈‖W₁‖ * (‖W₁‖ + ‖W₂‖) / det2 W₁ W₂⌉ : ℝ) + 1 = (B : ℝ) := by simp [B]
            linarith
          have habs : -B ≤ b ∧ b ≤ B := by
            have h1 := abs_le.mp hceil
            exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          exact habs
      exact hab1_min (a, b) hmem
    · linarith
  -- Show gcd(a₁, b₁) = 1
  have hgcd1 : Int.gcd a₁ b₁ = 1 := by
    set g : ℕ := Int.gcd a₁ b₁
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have ha0 : a₁ = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
      have hb0 : b₁ = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
      exact hab1_ne (Prod.ext ha0 hb0)
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    have hda : (g : ℤ) ∣ a₁ := Int.gcd_dvd_left a₁ b₁
    have hdb : (g : ℤ) ∣ b₁ := Int.gcd_dvd_right a₁ b₁
    obtain ⟨a', ha'⟩ := hda
    obtain ⟨b', hb'⟩ := hdb
    have hab'_ne : (a', b') ≠ (0, 0) := by
      rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp at ha' hb'; exact hab1_ne (Prod.ext ha' hb')
    have hv1_pos : 0 < ‖(a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂‖ := by
      by_contra h0
      have hz : (a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      have hbinj := basisLin_injective hdet.ne'
      have hx0 : basisLin W₁ W₂ (WithLp.toLp 2 ![(a₁ : ℝ), (b₁ : ℝ)]) = basisLin W₁ W₂ 0 := by
        rw [basisLin_apply, map_zero]; simpa using hz
      have hxy := hbinj hx0
      have ha0 : (a₁ : ℝ) = 0 := by
        have := congrArg (fun z : E2 => z 0) hxy; simpa using this
      have hb0 : (b₁ : ℝ) = 0 := by
        have := congrArg (fun z : E2 => z 1) hxy; simpa using this
      exact hab1_ne (Prod.ext (by exact_mod_cast ha0) (by exact_mod_cast hb0))
    have hscale : (a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂ = (g : ℝ) • ((a' : ℝ) • W₁ + (b' : ℝ) • W₂) := by
      rw [ha', hb']; push_cast; rw [smul_add, smul_smul, smul_smul]
    have hnorm : ‖(a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂‖ = (g : ℝ) * ‖(a' : ℝ) • W₁ + (b' : ℝ) • W₂‖ := by
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hg_pos)]
    have hmin' := hmin_all a' b' hab'_ne
    have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    nlinarith
  -- Construct unimodular partner via Bezout, then size-reduce by round
  set a₂' : ℤ := -Int.gcdB a₁ b₁
  set b₂' : ℤ := Int.gcdA a₁ b₁
  have hbez : a₁ * b₂' - b₁ * a₂' = 1 := by
    have h := Int.gcd_eq_gcd_ab a₁ b₁
    rw [hgcd1, Nat.cast_one] at h
    dsimp only [a₂', b₂']; linarith
  set v₁ : E2 := (a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂
  set u₂ : E2 := (a₂' : ℝ) • W₁ + (b₂' : ℝ) • W₂
  have hv1_pos : 0 < ‖v₁‖ := by
    have hdet' : det2 v₁ u₂ = det2 W₁ W₂ := by
      dsimp only [v₁, u₂]; rw [det2_linear_comb]
      have h1 : (a₁ : ℝ) * (b₂' : ℝ) - (b₁ : ℝ) * (a₂' : ℝ) = 1 := by exact_mod_cast hbez
      rw [h1, one_mul]
    by_contra h0
    have hz : v₁ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hz] at hdet'; unfold det2 at hdet' hdet; simp at hdet'; linarith only [hdet', hdet]
  set q : ℤ := round ((v₁ 0 * u₂ 0 + v₁ 1 * u₂ 1) / ‖v₁‖ ^ 2)
  set a₂ : ℤ := a₂' - q * a₁
  set b₂ : ℤ := b₂' - q * b₁
  refine ⟨a₁, b₁, a₂, b₂, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a₂, b₂]; linarith
  · rw [det2_linear_comb]
    have h1 : (a₁ : ℝ) * (b₂ : ℝ) - (b₁ : ℝ) * (a₂ : ℝ) = 1 := by
      have : a₁ * b₂ - b₁ * a₂ = 1 := by dsimp only [a₂, b₂]; linarith
      exact_mod_cast this
    rw [h1, one_mul]
  · exact hlam a₁ b₁ hab1_ne
  · have hab2_ne : (a₂, b₂) ≠ (0, 0) := by
      rintro h; obtain ⟨h2a, h2b⟩ := Prod.mk.inj h
      have : a₁ * b₂ - b₁ * a₂ = 1 := by dsimp only [a₂, b₂]; linarith
      rw [h2a, h2b] at this; norm_num at this
    exact hmin_all a₂ b₂ hab2_ne
  · have hv2_eq : (a₂ : ℝ) • W₁ + (b₂ : ℝ) • W₂ = u₂ - (q : ℝ) • v₁ := by
      dsimp only [a₂, b₂, u₂, v₁]; push_cast
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv2_eq]
    have hv1_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = ‖v₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hdot : v₁ 0 * (u₂ - (q : ℝ) • v₁) 0 + v₁ 1 * (u₂ - (q : ℝ) • v₁) 1 =
        ‖v₁‖ ^ 2 * ((v₁ 0 * u₂ 0 + v₁ 1 * u₂ 1) / ‖v₁‖ ^ 2 - (q : ℝ)) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : ‖v₁‖ ^ 2 ≠ 0 := (sq_pos_of_pos hv1_pos).ne'
      field_simp [hne]
      rw [← hv1_sq]; ring
    rw [hdot, abs_mul, abs_of_pos (sq_pos_of_pos hv1_pos)]
    have hround : |(v₁ 0 * u₂ 0 + v₁ 1 * u₂ 1) / ‖v₁‖ ^ 2 - (q : ℝ)| ≤ 1 / 2 :=
      abs_sub_round _
    nlinarith [sq_pos_of_pos hv1_pos]

/-- Counting lattice points `k₁ • v₁ + k₂ • v₂` in disk of radius `R0` for a Lagrange-reduced basis. -/
private lemma lattice_Kset_count_approx {v₁ v₂ : E2} {M : ℕ} {s T : ℝ}
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hs_pos : 0 < s) (hT : 0 ≤ T)
    (hdet_v_eq : det2 v₁ v₂ = (M : ℝ) * s)
    (hv1_M : (M : ℝ) ≤ ‖v₁‖ ^ 2) (hv1_le_v2 : ‖v₁‖ ≤ ‖v₂‖)
    (hlag_lin : (3 / 4 : ℝ) * (‖v₁‖ * ‖v₂‖) ≤ (M : ℝ) * s)
    (hlag_up : ‖v₁‖ * ‖v₂‖ ≤ (4 / 3 : ℝ) * ((M : ℝ) * s)) :
    let R0 : ℝ := Real.sqrt T
    let Kmax : ℤ := ⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ + 1
    let Kset : Finset (ℤ × ℤ) :=
      (Finset.Icc (-Kmax) Kmax ×ˢ Finset.Icc (-Kmax) Kmax).filter fun kk =>
        ‖(kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂‖ ≤ R0
    |(Kset.card : ℝ) - Real.pi * T / ((M : ℝ) * s)| ≤
      50 * (Real.sqrt (T / (M : ℝ)) + 1) := by
  intro R0 Kmax Kset
  have hv1_pos : 0 < ‖v₁‖ := by nlinarith only [hv1_M, hM_pos, norm_nonneg v₁]
  have hv2_pos : 0 < ‖v₂‖ := by linarith only [hv1_pos, hv1_le_v2]
  have hR0_nn : 0 ≤ R0 := Real.sqrt_nonneg T
  have hR0_sq : R0 ^ 2 = T := Real.sq_sqrt hT
  have hv1_ge_sqrtM : Real.sqrt (M : ℝ) ≤ ‖v₁‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v₁)]; exact Real.sqrt_le_sqrt hv1_M
  have hsqrt_div : R0 / Real.sqrt (M : ℝ) = Real.sqrt (T / (M : ℝ)) := by
    rw [Real.sqrt_div hT]
  by_cases hcase : ‖v₂‖ ≤ R0 / 4
  · -- Case A: Fundamental parallelogram tiling in EuclideanSpace ℝ (Fin 2)
    set d0 : ℝ := ‖v₁‖ + ‖v₂‖
    have hd0_le : d0 ≤ R0 / 2 := by linarith only [hv1_le_v2, hcase]
    have hd0_pos : 0 < d0 := by positivity
    let P0 : Set E2 := basisLin v₁ v₂ '' unitBox
    have hP0_vol : volume P0 = ENNReal.ofReal ((M : ℝ) * s) := by
      rw [volume_basisLin_unitBox, hdet_v_eq, abs_of_pos (mul_pos hM_pos hs_pos)]
    have hP0_diam : ∀ y ∈ P0, ‖y‖ ≤ d0 := by
      rintro y ⟨x, hx, rfl⟩
      rw [basisLin_apply]
      calc ‖x 0 • v₁ + x 1 • v₂‖ ≤ ‖x 0 • v₁‖ + ‖x 1 • v₂‖ := norm_add_le _ _
        _ = |x 0| * ‖v₁‖ + |x 1| * ‖v₂‖ := by simp [norm_smul]
        _ ≤ 1 * ‖v₁‖ + 1 * ‖v₂‖ := by
            have h0 : |x 0| ≤ 1 := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2.le
            have h1 : |x 1| ≤ 1 := by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.le
            nlinarith only [h0, h1, norm_nonneg v₁, norm_nonneg v₂]
        _ = d0 := by ring
    let tile : ℤ × ℤ → Set E2 := fun kk =>
      (fun y => ((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂) + y) '' P0
    have hdet_ne : det2 v₁ v₂ ≠ 0 := by rw [hdet_v_eq]; positivity
    let eLin : E2 ≃ₗ[ℝ] E2 :=
      LinearEquiv.ofBijective (basisLin v₁ v₂) ⟨basisLin_injective hdet_ne, basisLin_surjective hdet_ne⟩
    have hP0_eq : P0 = eLin '' unitBox := rfl
    have hP0_meas : MeasurableSet P0 := by
      rw [hP0_eq]
      exact eLin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
        measurableSet_unitBox
    have htile_meas : ∀ kk : ℤ × ℤ, MeasurableSet (tile kk) := fun kk =>
      (MeasurableEquiv.addLeft ((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂)).measurableSet_image.mpr hP0_meas
    have htile_vol : ∀ kk : ℤ × ℤ, volume (tile kk) = ENNReal.ofReal ((M : ℝ) * s) := by
      intro kk
      dsimp only [tile]
      have hpre : (fun y => ((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂) + y) '' P0 =
          (fun y => (-(((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂))) + y) ⁻¹' P0 := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, neg_add_cancel_left]; exact hx,
               fun hy => ⟨-(((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂)) + y, hy, by abel⟩⟩
      rw [hpre, measure_preimage_add, hP0_vol]
    have htile_disj : Pairwise (Function.onFun Disjoint tile) := by
      intro kk₁ kk₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨y₁, ⟨x₁, hx₁, rfl⟩, hz₁⟩ ⟨y₂, ⟨x₂, hx₂, rfl⟩, hz₂⟩
      have heq1 : eLin (WithLp.toLp 2 ![(kk₁.1 : ℝ) + x₁ 0, (kk₁.2 : ℝ) + x₁ 1]) = z := by
        rw [← hz₁]; change basisLin v₁ v₂ _ = _
        rw [basisLin_apply, basisLin_apply]
        ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> ring
      have heq2 : eLin (WithLp.toLp 2 ![(kk₂.1 : ℝ) + x₂ 0, (kk₂.2 : ℝ) + x₂ 1]) = z := by
        rw [← hz₂]; change basisLin v₁ v₂ _ = _
        rw [basisLin_apply, basisLin_apply]
        ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> ring
      have harg := eLin.injective (heq1.trans heq2.symm)
      have h0 : (kk₁.1 : ℝ) + x₁ 0 = (kk₂.1 : ℝ) + x₂ 0 := by
        have := congrArg (fun u : E2 => u 0) harg; simpa using this
      have h1 : (kk₁.2 : ℝ) + x₁ 1 = (kk₂.2 : ℝ) + x₂ 1 := by
        have := congrArg (fun u : E2 => u 1) harg; simpa using this
      have hk1 : kk₁.1 = kk₂.1 := by
        have hlt1 : (kk₁.1 : ℝ) < (kk₂.1 : ℝ) + 1 := by linarith only [h0, hx₁.1.1, hx₂.1.2]
        have hlt2 : (kk₂.1 : ℝ) < (kk₁.1 : ℝ) + 1 := by linarith only [h0, hx₂.1.1, hx₁.1.2]
        have hi1 : kk₁.1 < kk₂.1 + 1 := by exact_mod_cast hlt1
        have hi2 : kk₂.1 < kk₁.1 + 1 := by exact_mod_cast hlt2
        omega
      have hk2 : kk₁.2 = kk₂.2 := by
        have hlt1 : (kk₁.2 : ℝ) < (kk₂.2 : ℝ) + 1 := by linarith only [h1, hx₁.2.1, hx₂.2.2]
        have hlt2 : (kk₂.2 : ℝ) < (kk₁.2 : ℝ) + 1 := by linarith only [h1, hx₂.2.1, hx₁.2.2]
        have hi1 : kk₁.2 < kk₂.2 + 1 := by exact_mod_cast hlt1
        have hi2 : kk₂.2 < kk₁.2 + 1 := by exact_mod_cast hlt2
        omega
      exact hne (Prod.ext hk1 hk2)
    have hunion_vol : volume (⋃ kk ∈ Kset, tile kk) =
        ENNReal.ofReal ((Kset.card : ℝ) * ((M : ℝ) * s)) := by
      rw [MeasureTheory.measure_biUnion_finset (fun a _ b _ hab => htile_disj hab)
        (fun kk _ => htile_meas kk)]
      simp only [htile_vol, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hup_eps : ∀ ε : ℝ, 0 < ε →
        (Kset.card : ℝ) * ((M : ℝ) * s) ≤ Real.pi * (R0 + d0 + ε) ^ 2 := by
      intro ε hε
      have hsub : (⋃ kk ∈ Kset, tile kk) ⊆ Metric.ball (0 : E2) (R0 + d0 + ε) := by
        rintro z hz
        simp only [Set.mem_iUnion] at hz
        obtain ⟨kk, hkk, y, hy, rfl⟩ := hz
        rw [Metric.mem_ball, dist_zero_right]
        have hkk_le : ‖(kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂‖ ≤ R0 := (mem_filter.mp hkk).2
        have hy_le : ‖y‖ ≤ d0 := hP0_diam y hy
        calc ‖((kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂) + y‖
            ≤ ‖(kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R0 + d0 := by linarith only [hkk_le, hy_le]
          _ < R0 + d0 + ε := by linarith only [hε]
      have hvm : volume (⋃ kk ∈ Kset, tile kk) ≤ volume (Metric.ball (0 : E2) (R0 + d0 + ε)) :=
        measure_mono hsub
      rw [hunion_vol, EuclideanSpace.volume_ball_fin_two] at hvm
      have hball : ENNReal.ofReal (R0 + d0 + ε) ^ 2 * ENNReal.ofReal Real.pi =
          ENNReal.ofReal (Real.pi * (R0 + d0 + ε) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]
      rw [hball] at hvm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvm
    have hup : (Kset.card : ℝ) * ((M : ℝ) * s) ≤ Real.pi * (R0 + d0) ^ 2 := by
      by_contra hlt; push Not at hlt
      set diff : ℝ := (Kset.card : ℝ) * ((M : ℝ) * s) - Real.pi * (R0 + d0) ^ 2
      have hdiff_pos : 0 < diff := by linarith only [hlt]
      set ε : ℝ := min 1 (diff / (4 * Real.pi * (R0 + d0 + 1)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hdiff_pos (by positivity))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε * (4 * Real.pi * (R0 + d0 + 1)) ≤ diff :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hle := hup_eps ε hε_pos
      have hexp : Real.pi * (R0 + d0 + ε) ^ 2 < Real.pi * (R0 + d0) ^ 2 + ε * (4 * Real.pi * (R0 + d0 + 1)) := by
        have h1 : (R0 + d0 + ε) ^ 2 - (R0 + d0) ^ 2 = ε * (2 * (R0 + d0) + ε) := by ring
        have h2 : ε * (2 * (R0 + d0) + ε) < ε * (4 * (R0 + d0 + 1)) := by
          nlinarith only [hε1, hε_pos, hR0_nn, hd0_pos]
        have h3 := mul_lt_mul_of_pos_left h2 Real.pi_pos
        linarith only [h1, h3]
      dsimp only [diff] at hdiff_pos hε2
      linarith only [hle, hexp, hε2]
    have hlo : Real.pi * (R0 - d0) ^ 2 ≤ (Kset.card : ℝ) * ((M : ℝ) * s) := by
      have hsub : Metric.ball (0 : E2) (R0 - d0) ⊆ ⋃ kk ∈ Kset, tile kk := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        set u : E2 := eLin.symm z
        set k1 : ℤ := ⌊u 0⌋
        set k2 : ℤ := ⌊u 1⌋
        let x : E2 := WithLp.toLp 2 ![u 0 - (k1 : ℝ), u 1 - (k2 : ℝ)]
        have hx_box : x ∈ unitBox := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · change 0 ≤ u 0 - (⌊u 0⌋ : ℝ); linarith only [Int.floor_le (u 0)]
          · change u 0 - (⌊u 0⌋ : ℝ) < 1; linarith only [Int.lt_floor_add_one (u 0)]
          · change 0 ≤ u 1 - (⌊u 1⌋ : ℝ); linarith only [Int.floor_le (u 1)]
          · change u 1 - (⌊u 1⌋ : ℝ) < 1; linarith only [Int.lt_floor_add_one (u 1)]
        have hz_eq : ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) + eLin x = z := by
          have hu_eq : WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)] + x = u := by
            ext i; fin_cases i <;> simp [x]
          have h1 : eLin (WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)]) + eLin x = z := by
            rw [← map_add, hu_eq, LinearEquiv.apply_symm_apply]
          have h2 : eLin (WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)]) = (k1 : ℝ) • v₁ + (k2 : ℝ) • v₂ := by
            change basisLin v₁ v₂ _ = _; rw [basisLin_apply]; simp
          rwa [h2] at h1
        have hkk_norm : ‖(k1 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := by
          have heq : (k1 : ℝ) • v₁ + (k2 : ℝ) • v₂ = z - eLin x := eq_sub_of_add_eq hz_eq
          rw [heq]
          have hx_le : ‖eLin x‖ ≤ d0 := hP0_diam (eLin x) ⟨x, hx_box, rfl⟩
          calc ‖z - eLin x‖ ≤ ‖z‖ + ‖eLin x‖ := norm_sub_le _ _
            _ ≤ R0 := by linarith only [hz, hx_le]
        have hkk_mem : (k1, k2) ∈ Kset := by
          simp only [Kset, mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, hkk_norm⟩
          · have hd1 : |(k1 : ℝ)| * ((M : ℝ) * s) ≤ R0 * ‖v₂‖ := by
              have heq : det2 ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) v₂ = (k1 : ℝ) * ((M : ℝ) * s) := by
                have := det2_linear_comb v₁ v₂ k1 k2 0 1; simp [hdet_v_eq] at this; exact this
              have h1 := abs_det2_le ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) v₂
              rw [heq, abs_mul, abs_of_pos (mul_pos hM_pos hs_pos)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right hkk_norm (norm_nonneg v₂))
            have hbd : |(k1 : ℝ)| ≤ (Kmax : ℝ) := by
              have h1 : |(k1 : ℝ)| ≤ R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s) := by
                rw [le_div_iff₀ (mul_pos hM_pos hs_pos)]; nlinarith only [hd1, hR0_nn, norm_nonneg v₁]
              have h2 := Int.le_ceil (R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s))
              have h3 : (⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ : ℝ) + 1 = (Kmax : ℝ) := by simp [Kmax]
              linarith only [h1, h2, h3]
            have h4 := abs_le.mp hbd
            exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
          · have hd2 : |(k2 : ℝ)| * ((M : ℝ) * s) ≤ ‖v₁‖ * R0 := by
              have heq : det2 v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) = (k2 : ℝ) * ((M : ℝ) * s) := by
                have := det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [hdet_v_eq] at this; exact this
              have h1 := abs_det2_le v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂)
              rw [heq, abs_mul, abs_of_pos (mul_pos hM_pos hs_pos)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left hkk_norm (norm_nonneg v₁))
            have hbd : |(k2 : ℝ)| ≤ (Kmax : ℝ) := by
              have h1 : |(k2 : ℝ)| ≤ R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s) := by
                rw [le_div_iff₀ (mul_pos hM_pos hs_pos)]; nlinarith only [hd2, hR0_nn, norm_nonneg v₂]
              have h2 := Int.le_ceil (R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s))
              have h3 : (⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ : ℝ) + 1 = (Kmax : ℝ) := by simp [Kmax]
              linarith only [h1, h2, h3]
            have h4 := abs_le.mp hbd
            exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
        simp only [Set.mem_iUnion]
        exact ⟨(k1, k2), hkk_mem, eLin x, ⟨x, hx_box, rfl⟩, hz_eq⟩
      have hvm : volume (Metric.ball (0 : E2) (R0 - d0)) ≤ volume (⋃ kk ∈ Kset, tile kk) :=
        measure_mono hsub
      rw [hunion_vol, EuclideanSpace.volume_ball_fin_two] at hvm
      have hball : ENNReal.ofReal (R0 - d0) ^ 2 * ENNReal.ofReal Real.pi =
          ENNReal.ofReal (Real.pi * (R0 - d0) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by linarith only [hd0_le, hR0_nn]), ← ENNReal.ofReal_mul (by positivity), mul_comm]
      rw [hball] at hvm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvm
    have hdiff_mul : |(Kset.card : ℝ) * ((M : ℝ) * s) - Real.pi * T| ≤ 3 * Real.pi * R0 * d0 := by
      rw [← hR0_sq, abs_le]
      constructor
      · have h1 : R0 ^ 2 - 3 * R0 * d0 ≤ (R0 - d0) ^ 2 := by
          nlinarith only [sq_nonneg d0, hR0_nn, hd0_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        linarith only [hlo, h2]
      · have h1 : (R0 + d0) ^ 2 ≤ R0 ^ 2 + 3 * R0 * d0 := by
          nlinarith only [hd0_le, hd0_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        linarith only [hup, h2]
    have hdiv_eq : (Kset.card : ℝ) - Real.pi * T / ((M : ℝ) * s) =
        ((Kset.card : ℝ) * ((M : ℝ) * s) - Real.pi * T) / ((M : ℝ) * s) := by
      field_simp [(mul_pos hM_pos hs_pos).ne']
    rw [hdiv_eq, abs_div, abs_of_pos (mul_pos hM_pos hs_pos), div_le_iff₀ (mul_pos hM_pos hs_pos)]
    have hd0_2v2 : d0 ≤ 2 * ‖v₂‖ := by linarith only [hv1_le_v2]
    have h3pi : 3 * Real.pi * R0 * d0 ≤ 32 * (R0 / Real.sqrt (M : ℝ)) * ((M : ℝ) * s) := by
      have h1 : 3 * Real.pi * R0 * d0 ≤ 24 * R0 * ‖v₂‖ := by
        have h1a : 3 * Real.pi * d0 ≤ 24 * ‖v₂‖ := by
          nlinarith only [hd0_2v2, Real.pi_lt_four, Real.pi_pos, hd0_pos]
        have h1b := mul_le_mul_of_nonneg_right h1a hR0_nn
        linarith only [h1b]
      have h2 : 24 * R0 * ‖v₂‖ * ‖v₁‖ ≤ 32 * R0 * ((M : ℝ) * s) := by
        nlinarith only [hlag_up, hR0_nn]
      have h3 : 24 * R0 * ‖v₂‖ ≤ 32 * (R0 / ‖v₁‖) * ((M : ℝ) * s) := by
        have hrew : 32 * (R0 / ‖v₁‖) * ((M : ℝ) * s) = (32 * R0 * ((M : ℝ) * s)) / ‖v₁‖ := by ring
        rw [hrew, le_div_iff₀ hv1_pos]; exact h2
      have h4 : R0 / ‖v₁‖ ≤ R0 / Real.sqrt (M : ℝ) :=
        div_le_div_of_nonneg_left hR0_nn (Real.sqrt_pos.mpr hM_pos) hv1_ge_sqrtM
      nlinarith only [h1, h3, h4, mul_pos hM_pos hs_pos]
    rw [hsqrt_div] at h3pi
    have hnn : 0 ≤ Real.sqrt (T / (M : ℝ)) := Real.sqrt_nonneg _
    nlinarith only [hdiff_mul, h3pi, hnn, mul_pos hM_pos hs_pos]
  · -- Case B: R0 / 4 < ‖v₂‖
    push Not at hcase
    have hK_le : (Kset.card : ℝ) ≤ 22 * Real.sqrt (T / (M : ℝ)) + 11 := by
      have hk2_bd : ∀ kk ∈ Kset, kk.2 ∈ Finset.Icc (-5 : ℤ) 5 := by
        intro ⟨k1, k2⟩ hkk
        have hnorm : ‖(k1 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := (mem_filter.mp hkk).2
        by_cases hR0 : R0 = 0
        · rw [hR0] at hnorm
          have hz : (k1 : ℝ) • v₁ + (k2 : ℝ) • v₂ = 0 :=
            norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
          have hdet_ne : det2 v₁ v₂ ≠ 0 := by rw [hdet_v_eq]; positivity
          have hx0 : basisLin v₁ v₂ (WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)]) = basisLin v₁ v₂ 0 := by
            rw [basisLin_apply, map_zero]; simpa using hz
          have hxy := basisLin_injective hdet_ne hx0
          have hk2R : (k2 : ℝ) = 0 := by
            have := congrArg (fun z : E2 => z 1) hxy; simpa using this
          have hk2Z : k2 = 0 := by exact_mod_cast hk2R
          rw [hk2Z]; exact Finset.mem_Icc.mpr (by omega)
        · have hR0_pos : 0 < R0 := lt_of_le_of_ne hR0_nn (Ne.symm hR0)
          have hd2 : |(k2 : ℝ)| * ((M : ℝ) * s) ≤ ‖v₁‖ * R0 := by
            have heq : det2 v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) = (k2 : ℝ) * ((M : ℝ) * s) := by
              have := det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [hdet_v_eq] at this; exact this
            have h1 := abs_det2_le v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂)
            rw [heq, abs_mul, abs_of_pos (mul_pos hM_pos hs_pos)] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg v₁))
          have h316 : (3 / 16 : ℝ) * (‖v₁‖ * R0) < (M : ℝ) * s := by
            nlinarith only [hlag_lin, hcase, hv1_pos]
          have hk2_lt6 : |(k2 : ℝ)| < 6 := by
            by_contra hge; push Not at hge
            nlinarith only [hd2, h316, hge, mul_pos hv1_pos hR0_pos]
          have habs := abs_lt.mp hk2_lt6
          have hi1 : -6 < k2 := by exact_mod_cast habs.1
          have hi2 : k2 < 6 := by exact_mod_cast habs.2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hfiber : ∀ k2 ∈ Finset.Icc (-5 : ℤ) 5,
          ((Kset.filter fun kk => kk.2 = k2).card : ℝ) ≤ 2 * Real.sqrt (T / (M : ℝ)) + 1 := by
        intro k2 _
        set F := Kset.filter fun kk => kk.2 = k2
        by_cases hne : F.Nonempty
        · set S1 : Finset ℤ := F.image Prod.fst
          have hS1_ne : S1.Nonempty := hne.image Prod.fst
          have hcard_eq : F.card = S1.card := by
            symm
            refine Finset.card_image_of_injOn fun a ha b hb h => ?_
            have ha2 : a.2 = k2 := (mem_filter.mp ha).2
            have hb2 : b.2 = k2 := (mem_filter.mp hb).2
            exact Prod.ext h (ha2.trans hb2.symm)
          set m0 : ℤ := S1.min' hS1_ne
          have hm0_mem : (m0, k2) ∈ F := by
            obtain ⟨⟨a, b⟩, hab, ha_eq⟩ := Finset.mem_image.mp (S1.min'_mem hS1_ne)
            have hb_eq : b = k2 := (mem_filter.mp hab).2
            dsimp only at ha_eq
            dsimp only [m0]
            rwa [← ha_eq, ← hb_eq]
          set L : ℕ := ⌊2 * R0 / ‖v₁‖⌋₊
          have hsub : S1 ⊆ Finset.Icc m0 (m0 + (L : ℤ)) := by
            intro k1 hk1
            have hge : m0 ≤ k1 := S1.min'_le k1 hk1
            obtain ⟨⟨a, b⟩, hab, ha_eq⟩ := Finset.mem_image.mp hk1
            have hb_eq : b = k2 := (mem_filter.mp hab).2
            have hk1_mem : (k1, k2) ∈ Kset := by
              dsimp only at ha_eq
              have := (mem_filter.mp hab).1; rwa [ha_eq, hb_eq] at this
            have hm0_K : (m0, k2) ∈ Kset := (mem_filter.mp hm0_mem).1
            have hn1 : ‖(k1 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := (mem_filter.mp hk1_mem).2
            have hn0 : ‖(m0 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := (mem_filter.mp hm0_K).2
            have hdiff_norm : ((k1 - m0 : ℤ) : ℝ) * ‖v₁‖ ≤ 2 * R0 := by
              have hvec : ((k1 - m0 : ℤ) : ℝ) • v₁ =
                  ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) - ((m0 : ℝ) • v₁ + (k2 : ℝ) • v₂) := by
                push_cast; module
              have h1 : ‖((k1 - m0 : ℤ) : ℝ) • v₁‖ ≤ 2 * R0 := by
                rw [hvec]; exact (norm_sub_le _ _).trans (by linarith only [hn1, hn0])
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k1 - m0))] at h1
              exact h1
            have hle_L : (k1 - m0).toNat ≤ L := by
              refine Nat.le_floor ?_
              rw [le_div_iff₀ hv1_pos]
              have hcast : ((k1 - m0).toNat : ℝ) = ((k1 - m0 : ℤ) : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k1 - m0)
              rwa [hcast]
            exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
          have hcard_le : S1.card ≤ L + 1 := by
            calc S1.card ≤ (Finset.Icc m0 (m0 + (L : ℤ))).card := Finset.card_le_card hsub
              _ = L + 1 := by rw [Int.card_Icc]; omega
          rw [hcard_eq]
          have hL_le : (L : ℝ) ≤ 2 * R0 / ‖v₁‖ := Nat.floor_le (by positivity)
          have hdiv_le : 2 * R0 / ‖v₁‖ ≤ 2 * Real.sqrt (T / (M : ℝ)) := by
            rw [← hsqrt_div]
            have hrew : 2 * R0 / ‖v₁‖ = 2 * (R0 / ‖v₁‖) := by ring
            rw [hrew]
            have h1 := div_le_div_of_nonneg_left hR0_nn (Real.sqrt_pos.mpr hM_pos) hv1_ge_sqrtM
            linarith only [h1]
          have hcast : (S1.card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hcard_le
          linarith only [hcast, hL_le, hdiv_le]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          positivity
      have hcard_sum : Kset.card = ∑ k2 ∈ Finset.Icc (-5 : ℤ) 5, (Kset.filter fun kk => kk.2 = k2).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext kk; simp only [Finset.mem_biUnion, mem_filter]
          exact ⟨fun h => ⟨kk.2, hk2_bd kk h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro kk h1 h2; exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hcard_sum, Nat.cast_sum]
      calc ∑ k2 ∈ Finset.Icc (-5 : ℤ) 5, ((Kset.filter fun kk => kk.2 = k2).card : ℝ)
          ≤ ∑ _k2 ∈ Finset.Icc (-5 : ℤ) 5, (2 * Real.sqrt (T / (M : ℝ)) + 1) :=
            Finset.sum_le_sum hfiber
        _ = 11 * (2 * Real.sqrt (T / (M : ℝ)) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : (Finset.Icc (-5 : ℤ) 5).card = 11 := by decide
            rw [this]; norm_num
        _ = 22 * Real.sqrt (T / (M : ℝ)) + 11 := by ring
    have hmain_le : Real.pi * T / ((M : ℝ) * s) ≤ 22 * Real.sqrt (T / (M : ℝ)) := by
      by_cases hR0 : R0 = 0
      · have hT0 : T = 0 := by rw [← hR0_sq, hR0]; norm_num
        rw [hT0]; simp
      · have hR0_pos : 0 < R0 := lt_of_le_of_ne hR0_nn (Ne.symm hR0)
        rw [div_le_iff₀ (mul_pos hM_pos hs_pos), ← hsqrt_div, ← hR0_sq]
        have h1 : (3 / 16 : ℝ) * (Real.sqrt (M : ℝ) * R0) ≤ (M : ℝ) * s := by
          have h1a : (3 / 16 : ℝ) * (‖v₁‖ * R0) ≤ (M : ℝ) * s := by nlinarith only [hlag_lin, hcase, hv1_pos]
          nlinarith only [h1a, hv1_ge_sqrtM, hR0_pos]
        have h2 : (R0 / Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ) * R0) = R0 ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr hM_pos).ne']
        have h3 : Real.pi * R0 ^ 2 ≤ (64 / 3 : ℝ) * (R0 / Real.sqrt (M : ℝ)) * ((M : ℝ) * s) := by
          have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hpos : 0 ≤ R0 / Real.sqrt (M : ℝ) := by positivity
          nlinarith only [h1, h2, hpi, hpos, sq_nonneg R0]
        have hpos_rhs : 0 ≤ (R0 / Real.sqrt (M : ℝ)) * ((M : ℝ) * s) := by positivity
        nlinarith only [h3, hpos_rhs]
    have hK_nn : (0 : ℝ) ≤ (Kset.card : ℝ) := Nat.cast_nonneg _
    have hm_nn : 0 ≤ Real.pi * T / ((M : ℝ) * s) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hK_le, hmain_le, hK_nn, hm_nn, Real.sqrt_nonneg (T / (M : ℝ))]

/-- Main 2D lattice point asymptotic for `Λ(M, r) = {(a, b) ∈ ℤ² : M ∣ a - r*b}`
inside the ellipse `a² + p³ b² ≤ T`. -/

theorem lattice_ellipse_count_approx_gen (c₁ c₂ M : ℕ) (r : ℤ) (T : ℝ)
    (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂) (hM : 1 ≤ M) (hT : 0 ≤ T)
    (hr : (M : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3) :
    let B := ⌊Real.sqrt T⌋₊
    let N := ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      fun ab => (M : ℤ) ∣ ab.1 - r * ab.2 ∧
        (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T).card
    |(N : ℝ) - Real.pi * T / ((M : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))| ≤
      50 * (Real.sqrt (T / (M : ℝ)) + 1) := by
  intro B N
  have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
  have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set s₁ : ℝ := (c₁ : ℝ) ^ (3 / 2 : ℝ)
  set s₂ : ℝ := (c₂ : ℝ) ^ (3 / 2 : ℝ)
  set s : ℝ := ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hs1_pos : 0 < s₁ := Real.rpow_pos_of_pos hc1_pos _
  have hs2_pos : 0 < s₂ := Real.rpow_pos_of_pos hc2_pos _
  have hs_eq : s₁ * s₂ = s := by
    dsimp only [s₁, s₂, s]; rw [Nat.cast_mul, Real.mul_rpow hc1_pos.le hc2_pos.le]
  have hs_pos : 0 < s := by rw [← hs_eq]; exact mul_pos hs1_pos hs2_pos
  have hs1_sq : s₁ ^ 2 = (c₁ : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast s₁ 2, ← Real.rpow_mul hc1_pos.le]; norm_num
  have hs2_sq : s₂ ^ 2 = (c₂ : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast s₂ 2, ← Real.rpow_mul hc2_pos.le]; norm_num
  let W₁ : E2 := WithLp.toLp 2 ![(M : ℝ) * s₁, 0]
  let W₂ : E2 := WithLp.toLp 2 ![(r : ℝ) * s₁, s₂]
  have hdetW : det2 W₁ W₂ = (M : ℝ) * s := by
    simp only [det2, W₁, W₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← hs_eq]; ring
  have hdetW_pos : 0 < det2 W₁ W₂ := by rw [hdetW]; positivity
  have hlamM : ∀ k₁ k₂ : ℤ, (k₁, k₂) ≠ (0, 0) →
      (M : ℝ) ≤ ‖(k₁ : ℝ) • W₁ + (k₂ : ℝ) • W₂‖ ^ 2 := by
    intro k₁ k₂ hk
    set a : ℤ := k₁ * (M : ℤ) + k₂ * r with ha_def
    set b : ℤ := k₂ with hb_def
    have hnorm : ‖(k₁ : ℝ) • W₁ + (k₂ : ℝ) • W₂‖ ^ 2 =
        (c₁ : ℝ) ^ 3 * (a : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((k₁ : ℝ) • W₁ + (k₂ : ℝ) • W₂) 0 = (a : ℝ) * s₁ := by
        change (k₁ : ℝ) * ((M : ℝ) * s₁) + (k₂ : ℝ) * ((r : ℝ) * s₁) = (a : ℝ) * s₁
        rw [ha_def]; push_cast; ring
      have h1 : ((k₁ : ℝ) • W₁ + (k₂ : ℝ) • W₂) 1 = s₂ * (b : ℝ) := by
        change (k₁ : ℝ) * 0 + (k₂ : ℝ) * s₂ = s₂ * (b : ℝ); rw [hb_def]; ring
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hs1_sq, hs2_sq]
      ring
    rw [hnorm]
    have hab_ne : (a, b) ≠ (0, 0) := by
      rintro h; obtain ⟨ha0, hb0⟩ := Prod.mk.inj h
      have hk2 : k₂ = 0 := hb0
      dsimp only [a] at ha0
      rw [hk2, zero_mul, add_zero] at ha0
      have hk1 : k₁ = 0 := (mul_eq_zero.mp ha0).resolve_right (by exact_mod_cast (by omega : M ≠ 0))
      exact hk (Prod.ext hk1 hk2)
    have hpos_int : (0 : ℤ) < (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := by
      have hc1_3 : (0 : ℤ) < (c₁ : ℤ) ^ 3 := pow_pos (by exact_mod_cast (by omega : 0 < c₁)) 3
      have hc2_3 : (0 : ℤ) < (c₂ : ℤ) ^ 3 := pow_pos (by exact_mod_cast (by omega : 0 < c₂)) 3
      by_cases hb : b = 0
      · have ha : a ≠ 0 := fun h => hab_ne (Prod.ext h hb)
        rw [hb]; nlinarith [sq_pos_of_ne_zero ha]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
    have hdvd_int : (M : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := by
      obtain ⟨t, ht⟩ := hr
      exact ⟨(c₁ : ℤ) ^ 3 * k₁ ^ 2 * (M : ℤ) + 2 * (c₁ : ℤ) ^ 3 * k₁ * k₂ * r + t * k₂ ^ 2,
        by dsimp only [a, b]; linear_combination k₂ ^ 2 * ht⟩
    exact_mod_cast Int.le_of_dvd hpos_int hdvd_int
  obtain ⟨a₁, b₁, a₂, b₂, hdet_ab, hdet_v, hv1_M, hv1_le_v2, hdot_le⟩ :=
    exists_lagrange_reduced_basis hdetW_pos hlamM
  set v₁ : E2 := (a₁ : ℝ) • W₁ + (b₁ : ℝ) • W₂
  set v₂ : E2 := (a₂ : ℝ) • W₁ + (b₂ : ℝ) • W₂
  have hv1_pos : 0 < ‖v₁‖ := by nlinarith only [hv1_M, hM_pos, norm_nonneg v₁]
  have hv2_pos : 0 < ‖v₂‖ := by linarith only [hv1_pos, hv1_le_v2]
  have hdet_v_eq : det2 v₁ v₂ = (M : ℝ) * s := hdet_v.trans hdetW
  have hlag_lo : (3 / 4 : ℝ) * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) ≤ ((M : ℝ) * s) ^ 2 := by
    have hid := det2_sq_add_inner_sq v₁ v₂
    rw [hdet_v_eq] at hid
    have hdot_sq : (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 ≤ (1 / 4 : ℝ) * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
      have h1 : |v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1| ≤ (1 / 2 : ℝ) * (‖v₁‖ * ‖v₂‖) := by
        nlinarith only [hdot_le, hv1_le_v2, norm_nonneg v₁]
      have h2 : (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 = |v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1| ^ 2 := (sq_abs _).symm
      rw [h2]; nlinarith only [h1, abs_nonneg (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1)]
    linarith only [hid, hdot_sq]
  have hlag_lin : (3 / 4 : ℝ) * (‖v₁‖ * ‖v₂‖) ≤ (M : ℝ) * s := by
    nlinarith only [hlag_lo, mul_pos hv1_pos hv2_pos, mul_pos hM_pos hs_pos]
  have hlag_up : ‖v₁‖ * ‖v₂‖ ≤ (4 / 3 : ℝ) * ((M : ℝ) * s) := by
    nlinarith only [hlag_lo, mul_pos hv1_pos hv2_pos, mul_pos hM_pos hs_pos]
  set R0 : ℝ := Real.sqrt T
  have hR0_nn : 0 ≤ R0 := Real.sqrt_nonneg T
  have hR0_sq : R0 ^ 2 = T := Real.sq_sqrt hT
  set Kmax : ℤ := ⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ + 1
  set Kset : Finset (ℤ × ℤ) :=
    (Finset.Icc (-Kmax) Kmax ×ˢ Finset.Icc (-Kmax) Kmax).filter fun kk =>
      ‖(kk.1 : ℝ) • v₁ + (kk.2 : ℝ) • v₂‖ ≤ R0
  have hN_eq_K : N = Kset.card := by
    let fwd : ℤ × ℤ → ℤ × ℤ := fun ab =>
      let q1 := (ab.1 - r * ab.2) / (M : ℤ)
      let q2 := ab.2
      (b₂ * q1 - a₂ * q2, -b₁ * q1 + a₁ * q2)
    refine Finset.card_bij (fun ab _ => fwd ab) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      have hm := mem_filter.mp hab
      have hdvd := hm.2.1
      have hell := hm.2.2
      set q1 : ℤ := (a - r * b) / (M : ℤ)
      have hq1 : a = q1 * (M : ℤ) + b * r := by
        have h1 : (M : ℤ) * q1 = a - r * b := Int.mul_ediv_cancel' hdvd
        linarith only [h1]
      set k1 : ℤ := b₂ * q1 - a₂ * b
      set k2 : ℤ := -b₁ * q1 + a₁ * b
      have hcomb : (k1 : ℝ) • v₁ + (k2 : ℝ) • v₂ = (q1 : ℝ) • W₁ + (b : ℝ) • W₂ := by
        have h1 : k1 * a₁ + k2 * a₂ = q1 := by dsimp only [k1, k2]; linear_combination q1 * hdet_ab
        have h2 : k1 * b₁ + k2 * b₂ = b := by dsimp only [k1, k2]; linear_combination b * hdet_ab
        have h1R : (k1 : ℝ) * (a₁ : ℝ) + (k2 : ℝ) * (a₂ : ℝ) = (q1 : ℝ) := by exact_mod_cast h1
        have h2R : (k1 : ℝ) * (b₁ : ℝ) + (k2 : ℝ) * (b₂ : ℝ) = (b : ℝ) := by exact_mod_cast h2
        dsimp only [v₁, v₂]
        ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          linear_combination W₁ _ * h1R + W₂ _ * h2R
      have hnorm_le : ‖(k1 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := by
        rw [hcomb]
        have hsq : ‖(q1 : ℝ) • W₁ + (b : ℝ) • W₂‖ ^ 2 =
            (c₁ : ℝ) ^ 3 * (a : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : ((q1 : ℝ) • W₁ + (b : ℝ) • W₂) 0 = (a : ℝ) * s₁ := by
            change (q1 : ℝ) * ((M : ℝ) * s₁) + (b : ℝ) * ((r : ℝ) * s₁) = (a : ℝ) * s₁
            have haR : (a : ℝ) = (q1 : ℝ) * (M : ℝ) + (b : ℝ) * (r : ℝ) := by exact_mod_cast hq1
            rw [haR]; ring
          have h1 : ((q1 : ℝ) • W₁ + (b : ℝ) • W₂) 1 = s₂ * (b : ℝ) := by
            change (q1 : ℝ) * 0 + (b : ℝ) * s₂ = s₂ * (b : ℝ); ring
          rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hs1_sq, hs2_sq]
          ring
        have hsq_le : ‖(q1 : ℝ) • W₁ + (b : ℝ) • W₂‖ ^ 2 ≤ R0 ^ 2 := by linarith only [hsq, hell, hR0_sq]
        nlinarith only [hsq_le, hR0_nn, norm_nonneg ((q1 : ℝ) • W₁ + (b : ℝ) • W₂)]
      simp only [Kset, fwd, mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hnorm_le⟩
      · have hd1 : |(k1 : ℝ)| * ((M : ℝ) * s) ≤ R0 * ‖v₂‖ := by
          have heq : det2 ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) v₂ = (k1 : ℝ) * ((M : ℝ) * s) := by
            have := det2_linear_comb v₁ v₂ k1 k2 0 1; simp [hdet_v_eq] at this; exact this
          have h1 := abs_det2_le ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) v₂
          rw [heq, abs_mul, abs_of_pos (mul_pos hM_pos hs_pos)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v₂))
        have hbd : |(k1 : ℝ)| ≤ (Kmax : ℝ) := by
          have h1 : |(k1 : ℝ)| ≤ R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s) := by
            rw [le_div_iff₀ (mul_pos hM_pos hs_pos)]; nlinarith only [hd1, hR0_nn, norm_nonneg v₁]
          have h2 := Int.le_ceil (R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s))
          have h3 : (⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ : ℝ) + 1 = (Kmax : ℝ) := by simp [Kmax]
          linarith only [h1, h2, h3]
        have h4 := abs_le.mp hbd
        exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
      · have hd2 : |(k2 : ℝ)| * ((M : ℝ) * s) ≤ ‖v₁‖ * R0 := by
          have heq : det2 v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂) = (k2 : ℝ) * ((M : ℝ) * s) := by
            have := det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [hdet_v_eq] at this; exact this
          have h1 := abs_det2_le v₁ ((k1 : ℝ) • v₁ + (k2 : ℝ) • v₂)
          rw [heq, abs_mul, abs_of_pos (mul_pos hM_pos hs_pos)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg v₁))
        have hbd : |(k2 : ℝ)| ≤ (Kmax : ℝ) := by
          have h1 : |(k2 : ℝ)| ≤ R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s) := by
            rw [le_div_iff₀ (mul_pos hM_pos hs_pos)]; nlinarith only [hd2, hR0_nn, norm_nonneg v₂]
          have h2 := Int.le_ceil (R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s))
          have h3 : (⌈R0 * (‖v₁‖ + ‖v₂‖) / ((M : ℝ) * s)⌉ : ℝ) + 1 = (Kmax : ℝ) := by simp [Kmax]
          linarith only [h1, h2, h3]
        have h4 := abs_le.mp hbd
        exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    · intro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hEq
      have hdvd := (mem_filter.mp hab).2.1
      have hdvd' := (mem_filter.mp hab').2.1
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      dsimp only [fwd] at h1 h2
      set q1 := (a - r * b) / (M : ℤ)
      set q1' := (a' - r * b') / (M : ℤ)
      have hq1 : q1 = q1' := by linear_combination a₁ * h1 + a₂ * h2 - (q1 - q1') * hdet_ab
      have hb : b = b' := by linear_combination b₁ * h1 + b₂ * h2 - (b - b') * hdet_ab
      have ha : a = a' := by
        have ha1 : (M : ℤ) * q1 = a - r * b := Int.mul_ediv_cancel' hdvd
        have ha2 : (M : ℤ) * q1' = a' - r * b' := Int.mul_ediv_cancel' hdvd'
        rw [hq1, hb] at ha1; linarith only [ha1, ha2]
      exact Prod.ext ha hb
    · intro ⟨k1, k2⟩ hk
      have hk_le : ‖(k1 : ℝ) • v₁ + (k2 : ℝ) • v₂‖ ≤ R0 := (mem_filter.mp hk).2
      set q1 : ℤ := k1 * a₁ + k2 * a₂
      set b : ℤ := k1 * b₁ + k2 * b₂
      set a : ℤ := q1 * (M : ℤ) + r * b
      have hcomb : (k1 : ℝ) • v₁ + (k2 : ℝ) • v₂ = (q1 : ℝ) • W₁ + (b : ℝ) • W₂ := by
        have h1R : (k1 : ℝ) * (a₁ : ℝ) + (k2 : ℝ) * (a₂ : ℝ) = (q1 : ℝ) := by exact_mod_cast (rfl : q1 = _)
        have h2R : (k1 : ℝ) * (b₁ : ℝ) + (k2 : ℝ) * (b₂ : ℝ) = (b : ℝ) := by exact_mod_cast (rfl : b = _)
        dsimp only [v₁, v₂]
        ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          linear_combination W₁ _ * h1R + W₂ _ * h2R
      have hell : (c₁ : ℝ) ^ 3 * (a : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b : ℝ) ^ 2 ≤ T := by
        have hsq : ‖(q1 : ℝ) • W₁ + (b : ℝ) • W₂‖ ^ 2 =
            (c₁ : ℝ) ^ 3 * (a : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : ((q1 : ℝ) • W₁ + (b : ℝ) • W₂) 0 = (a : ℝ) * s₁ := by
            change (q1 : ℝ) * ((M : ℝ) * s₁) + (b : ℝ) * ((r : ℝ) * s₁) = (a : ℝ) * s₁
            have haR : (a : ℝ) = (q1 : ℝ) * (M : ℝ) + (r : ℝ) * (b : ℝ) := by exact_mod_cast (rfl : a = _)
            rw [haR]; ring
          have h1 : ((q1 : ℝ) • W₁ + (b : ℝ) • W₂) 1 = s₂ * (b : ℝ) := by
            change (q1 : ℝ) * 0 + (b : ℝ) * s₂ = s₂ * (b : ℝ); ring
          rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hs1_sq, hs2_sq]
          ring
        rw [← hsq, ← hcomb, ← hR0_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hk_le 2
      have hc1_3 : (1 : ℝ) ≤ (c₁ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hc1)
      have hc2_3 : (1 : ℝ) ≤ (c₂ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hc2)
      have ha_bd : -(B : ℤ) ≤ a ∧ a ≤ (B : ℤ) := by
        have h1 : |(a : ℝ)| ≤ R0 := by
          have hsq : (a : ℝ) ^ 2 ≤ R0 ^ 2 := by
            nlinarith only [hell, hR0_sq, hc1_3, hc2_3, sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
          rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR0_nn)
        have hnat : a.natAbs ≤ B := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1)
        constructor <;> omega
      have hb_bd : -(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) := by
        have h1 : |(b : ℝ)| ≤ R0 := by
          have hsq : (b : ℝ) ^ 2 ≤ R0 ^ 2 := by
            nlinarith only [hell, hR0_sq, hc1_3, hc2_3, sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
          rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR0_nn)
        have hnat : b.natAbs ≤ B := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1)
        constructor <;> omega
      have hdvd : (M : ℤ) ∣ a - r * b := ⟨q1, by dsimp only [a]; ring⟩
      refine ⟨(a, b), mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha_bd,
        Finset.mem_Icc.mpr hb_bd⟩, hdvd, hell⟩, ?_⟩
      dsimp only [fwd]
      have hdiv : (a - r * b) / (M : ℤ) = q1 := by
        rw [show a - r * b = (M : ℤ) * q1 by dsimp only [a]; ring,
            Int.mul_ediv_cancel_left q1 (by exact_mod_cast (by omega : M ≠ 0))]
      rw [hdiv]
      ext
      · dsimp only [q1, b]; linear_combination k1 * hdet_ab
      · dsimp only [q1, b]; linear_combination k2 * hdet_ab
  rw [hN_eq_K]
  exact lattice_Kset_count_approx hM_pos hs_pos hT hdet_v_eq hv1_M hv1_le_v2 hlag_lin hlag_up

end E1081Part2


open scoped Classical NumberTheorySymbols

namespace E1081Part2

open Real Finset Set E1081Part2Reused

/- ### 2. CRT helpers and quadratic root sets for `c₁^3 a^2 + c₂^3 b^2 ≡ 0 (mod m)` -/

private lemma exists_sqrt_neg_cube_gen {c₁ c₂ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓc1 : ¬ ℓ ∣ c₁)
    (hJ : J((-(c₁ * c₂ : ℤ)) | ℓ) = 1) :
    ∃ s : ℤ, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r ^ 2 = -((c₁ : ZMod ℓ) * (c₂ : ZMod ℓ)) := by rw [sq]; simpa using hr.symm
  have hc1_ne : (c₁ : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set sZ : ZMod ℓ := r * (c₂ : ZMod ℓ) * ((c₁ : ZMod ℓ) ^ 2)⁻¹
  refine ⟨(sZ.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp only [sZ]
  have hsq : (c₁ : ZMod ℓ) ^ 4 ≠ 0 := pow_ne_zero 4 hc1_ne
  have hval : (c₁ : ZMod ℓ) ^ 3 * (r * (c₂ : ZMod ℓ) * ((c₁ : ZMod ℓ) ^ 2)⁻¹) ^ 2 + (c₂ : ZMod ℓ) ^ 3 =
      ((c₁ : ZMod ℓ) ^ 3 * (c₂ : ZMod ℓ) ^ 2 * (r ^ 2 + (c₁ : ZMod ℓ) * (c₂ : ZMod ℓ))) / (c₁ : ZMod ℓ) ^ 4 := by
    field_simp [hc1_ne]
  rw [hval, hr', neg_add_cancel, mul_zero, zero_div]

private lemma crt_int_pair {m₁ m₂ : ℕ} (hm1 : 0 < m₁) (hm2 : 0 < m₂) (hcop : m₁.Coprime m₂)
    (r₁ r₂ : ℤ) :
    ∃ R : ℤ, (m₁ : ℤ) ∣ R - r₁ ∧ (m₂ : ℤ) ∣ R - r₂ := by
  let a₁ : ℕ := (r₁ % (m₁ : ℤ)).toNat
  let a₂ : ℕ := (r₂ % (m₂ : ℤ)).toNat
  have ha1 : (a₁ : ℤ) = r₁ % (m₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r₁ (by omega))
  have ha2 : (a₂ : ℤ) = r₂ % (m₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r₂ (by omega))
  obtain ⟨cval, hc1, hc2⟩ := Nat.chineseRemainder hcop a₁ a₂
  refine ⟨(cval : ℤ), ?_, ?_⟩
  · have h1 : (cval : ℤ) % (m₁ : ℤ) = r₁ % (m₁ : ℤ) := by
      have hm : cval % m₁ = a₁ % m₁ := hc1
      have hlt : a₁ < m₁ := by
        have := Int.emod_lt_of_pos r₁ (by exact_mod_cast hm1 : (0 : ℤ) < m₁); omega
      rw [Nat.mod_eq_of_lt hlt] at hm
      rw [← Int.natCast_emod, hm, ha1]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
  · have h2 : (cval : ℤ) % (m₂ : ℤ) = r₂ % (m₂ : ℤ) := by
      have hm : cval % m₂ = a₂ % m₂ := hc2
      have hlt : a₂ < m₂ := by
        have := Int.emod_lt_of_pos r₂ (by exact_mod_cast hm2 : (0 : ℤ) < m₂); omega
      rw [Nat.mod_eq_of_lt hlt] at hm
      rw [← Int.natCast_emod, hm, ha2]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)

private lemma crt_system_primes_gen {c₁ c₂ m₀ : ℕ} (hm0 : 0 < m₀) {r : ℤ}
    (hr : (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3)
    (H : Finset ℕ) (hH : ∀ ℓ ∈ H, ℓ.Prime ∧ ¬ ℓ ∣ m₀)
    (s : ℕ → ℤ) (hs : ∀ ℓ ∈ H, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * (s ℓ) ^ 2 + (c₂ : ℤ) ^ 3) :
    ∃ R : ℤ, (m₀ : ℤ) ∣ R - r ∧ (∀ ℓ ∈ H, (ℓ : ℤ) ∣ R - s ℓ) ∧
      ((m₀ * ∏ ℓ ∈ H, ℓ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * R ^ 2 + (c₂ : ℤ) ^ 3 := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨r, by simp, by simp, by simpa using hr⟩
  | @insert q H' hqH ih =>
    have hq_info := hH q (mem_insert_self q H')
    have hH' : ∀ ℓ ∈ H', ℓ.Prime ∧ ¬ ℓ ∣ m₀ := fun ℓ hℓ => hH ℓ (mem_insert_of_mem hℓ)
    have hs' : ∀ ℓ ∈ H', (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * (s ℓ) ^ 2 + (c₂ : ℤ) ^ 3 :=
      fun ℓ hℓ => hs ℓ (mem_insert_of_mem hℓ)
    obtain ⟨R', hR'_m0, hR'_H, hR'_sq⟩ := ih hH' hs'
    set M' : ℕ := m₀ * ∏ ℓ ∈ H', ℓ
    have hM'_pos : 0 < M' := Nat.mul_pos hm0 (Finset.prod_pos fun ℓ hℓ => (hH' ℓ hℓ).1.pos)
    have hcop_q : M'.Coprime q := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (hq_info.1.coprime_iff_not_dvd.mpr hq_info.2).symm
      · exact Nat.Coprime.prod_left fun ℓ hℓ =>
          (Nat.coprime_primes (hH' ℓ hℓ).1 hq_info.1).mpr fun heq => hqH (heq ▸ hℓ)
    obtain ⟨R, hR_M', hR_q⟩ := crt_int_pair hM'_pos hq_info.1.pos hcop_q R' (s q)
    refine ⟨R, ?_, ?_, ?_⟩
    · have hm0_dvd : (m₀ : ℤ) ∣ (M' : ℤ) := by exact_mod_cast dvd_mul_right m₀ _
      have h1 : (m₀ : ℤ) ∣ R - R' := hm0_dvd.trans hR_M'
      have h2 : R - r = (R - R') + (R' - r) := by ring
      rw [h2]; exact dvd_add h1 hR'_m0
    · intro ℓ hℓ
      rcases mem_insert.mp hℓ with rfl | hℓ'
      · exact hR_q
      · have hℓ_dvd : (ℓ : ℤ) ∣ (M' : ℤ) := by
          exact_mod_cast (Finset.dvd_prod_of_mem _ hℓ').trans (dvd_mul_left _ m₀)
        have h1 : (ℓ : ℤ) ∣ R - R' := hℓ_dvd.trans hR_M'
        have h2 : R - s ℓ = (R - R') + (R' - s ℓ) := by ring
        rw [h2]; exact dvd_add h1 (hR'_H ℓ hℓ')
    · rw [Finset.prod_insert hqH, show m₀ * (q * ∏ ℓ ∈ H', ℓ) = M' * q by dsimp only [M']; ring,
          Nat.cast_mul]
      have h1 : (M' : ℤ) ∣ (c₁ : ℤ) ^ 3 * R ^ 2 + (c₂ : ℤ) ^ 3 := by
        have hdiff : (c₁ : ℤ) ^ 3 * R ^ 2 + (c₂ : ℤ) ^ 3 =
            (R - R') * ((c₁ : ℤ) ^ 3 * (R + R')) + ((c₁ : ℤ) ^ 3 * R' ^ 2 + (c₂ : ℤ) ^ 3) := by ring
        rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_left hR_M' _) hR'_sq
      have h2 : (q : ℤ) ∣ (c₁ : ℤ) ^ 3 * R ^ 2 + (c₂ : ℤ) ^ 3 := by
        have hsq := hs q (mem_insert_self q H')
        have hdiff : (c₁ : ℤ) ^ 3 * R ^ 2 + (c₂ : ℤ) ^ 3 =
            (R - s q) * ((c₁ : ℤ) ^ 3 * (R + s q)) + ((c₁ : ℤ) ^ 3 * (s q) ^ 2 + (c₂ : ℤ) ^ 3) := by ring
        rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_left hR_q _) hsq
      have hcopZ : IsCoprime (M' : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_q
      exact hcopZ.mul_dvd h1 h2

private lemma exists_root_set_gen {c₁ c₂ m₀ : ℕ} (hm0_sf : Squarefree m₀)
    (hm0_c1 : ∀ q ∈ m₀.primeFactors, ¬ q ∣ c₁)
    (hm0_J : ∀ q ∈ m₀.primeFactors, J((-(c₁ * c₂ : ℤ)) | q) = 1) :
    ∃ Rset : Finset ℤ,
      Rset.card ≤ 2 ^ m₀.primeFactors.card ∧
      (∀ r ∈ Rset, (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3) ∧
      (∀ a b : ℤ, (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 →
        ∃ r ∈ Rset, (m₀ : ℤ) ∣ a - r * b) := by
  have hm0_eq := Nat.prod_primeFactors_of_squarefree hm0_sf
  suffices h : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ ¬ q ∣ c₁ ∧ J((-(c₁ * c₂ : ℤ)) | q) = 1) →
      ∃ Rset : Finset ℤ,
        Rset.card ≤ 2 ^ S.card ∧
        (∀ r ∈ Rset, ((∏ q ∈ S, q : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3) ∧
        (∀ a b : ℤ, ((∏ q ∈ S, q : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 →
          ∃ r ∈ Rset, ((∏ q ∈ S, q : ℕ) : ℤ) ∣ a - r * b) by
    obtain ⟨Rset, hcard, hsq, hcov⟩ := h m₀.primeFactors fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors hq, hm0_c1 q hq, hm0_J q hq⟩
    rw [hm0_eq] at hsq hcov
    exact ⟨Rset, hcard, hsq, hcov⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨{0}, by simp, by simp, fun a b _ => ⟨0, by simp, by simp⟩⟩
  | @insert q T hqT ih =>
    intro hS
    have hq_pr := (hS q (mem_insert_self q T)).1
    have hq_c1 := (hS q (mem_insert_self q T)).2.1
    have hq_J := (hS q (mem_insert_self q T)).2.2
    have hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ¬ ℓ ∣ c₁ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1 :=
      fun ℓ hℓ => hS ℓ (mem_insert_of_mem hℓ)
    obtain ⟨Rset', hcard', hsq', hcov'⟩ := ih hT
    obtain ⟨s, hs⟩ := exists_sqrt_neg_cube_gen hq_pr hq_c1 hq_J
    set M' : ℕ := ∏ ℓ ∈ T, ℓ
    have hM'_pos : 0 < M' := Finset.prod_pos fun ℓ hℓ => (hT ℓ hℓ).1.pos
    have hcop : M'.Coprime q := Nat.Coprime.prod_left fun ℓ hℓ =>
      (Nat.coprime_primes (hT ℓ hℓ).1 hq_pr).mpr fun heq => hqT (heq ▸ hℓ)
    have hcopZ : IsCoprime (M' : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    let liftPlus : ℤ → ℤ := fun r' => (crt_int_pair hM'_pos hq_pr.pos hcop r' s).choose
    let liftMinus : ℤ → ℤ := fun r' => (crt_int_pair hM'_pos hq_pr.pos hcop r' (-s)).choose
    refine ⟨Rset'.image liftPlus ∪ Rset'.image liftMinus, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hqT, pow_succ]
      calc (Rset'.image liftPlus ∪ Rset'.image liftMinus).card
          ≤ (Rset'.image liftPlus).card + (Rset'.image liftMinus).card := Finset.card_union_le _ _
        _ ≤ Rset'.card + Rset'.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ T.card + 2 ^ T.card := add_le_add hcard' hcard'
        _ = 2 ^ T.card * 2 := by ring
    · intro R hR
      rw [Finset.prod_insert hqT, mul_comm, Nat.cast_mul]
      rcases Finset.mem_union.mp hR with hP | hM
      · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hP
        have hspec := (crt_int_pair hM'_pos hq_pr.pos hcop r' s).choose_spec
        have h1 : (M' : ℤ) ∣ (c₁ : ℤ) ^ 3 * liftPlus r' ^ 2 + (c₂ : ℤ) ^ 3 := by
          have hd : (c₁ : ℤ) ^ 3 * liftPlus r' ^ 2 + (c₂ : ℤ) ^ 3 =
              (liftPlus r' - r') * ((c₁ : ℤ) ^ 3 * (liftPlus r' + r')) + ((c₁ : ℤ) ^ 3 * r' ^ 2 + (c₂ : ℤ) ^ 3) := by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left hspec.1 _) (hsq' r' hr')
        have h2 : (q : ℤ) ∣ (c₁ : ℤ) ^ 3 * liftPlus r' ^ 2 + (c₂ : ℤ) ^ 3 := by
          have hd : (c₁ : ℤ) ^ 3 * liftPlus r' ^ 2 + (c₂ : ℤ) ^ 3 =
              (liftPlus r' - s) * ((c₁ : ℤ) ^ 3 * (liftPlus r' + s)) + ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) := by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left hspec.2 _) hs
        exact hcopZ.mul_dvd h1 h2
      · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hM
        have hspec := (crt_int_pair hM'_pos hq_pr.pos hcop r' (-s)).choose_spec
        have h1 : (M' : ℤ) ∣ (c₁ : ℤ) ^ 3 * liftMinus r' ^ 2 + (c₂ : ℤ) ^ 3 := by
          have hd : (c₁ : ℤ) ^ 3 * liftMinus r' ^ 2 + (c₂ : ℤ) ^ 3 =
              (liftMinus r' - r') * ((c₁ : ℤ) ^ 3 * (liftMinus r' + r')) + ((c₁ : ℤ) ^ 3 * r' ^ 2 + (c₂ : ℤ) ^ 3) := by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left hspec.1 _) (hsq' r' hr')
        have h2 : (q : ℤ) ∣ (c₁ : ℤ) ^ 3 * liftMinus r' ^ 2 + (c₂ : ℤ) ^ 3 := by
          have hd : (c₁ : ℤ) ^ 3 * liftMinus r' ^ 2 + (c₂ : ℤ) ^ 3 =
              (liftMinus r' - (-s)) * ((c₁ : ℤ) ^ 3 * (liftMinus r' + (-s))) + ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) := by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left hspec.2 _) hs
        exact hcopZ.mul_dvd h1 h2
    · intro a b hab
      rw [Finset.prod_insert hqT, mul_comm, Nat.cast_mul] at hab ⊢
      have hm_dvd : (M' : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := (dvd_mul_right _ _).trans hab
      have hq_dvd : (q : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := (dvd_mul_left _ _).trans hab
      obtain ⟨r', hr', hM'_lin⟩ := hcov' a b hm_dvd
      have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_pr
      have hq_ndvd_c1_3 : ¬ (q : ℤ) ∣ (c₁ : ℤ) ^ 3 := fun h =>
        hq_c1 (by exact_mod_cast hq_prime_int.dvd_of_dvd_pow h)
      have hq_prod_c1 : (q : ℤ) ∣ (c₁ : ℤ) ^ 3 * ((a - s * b) * (a + s * b)) := by
        have hd : (c₁ : ℤ) ^ 3 * ((a - s * b) * (a + s * b)) =
            ((c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2) - b ^ 2 * ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) := by ring
        rw [hd]; exact dvd_sub hq_dvd (dvd_mul_of_dvd_right hs _)
      have hq_prod : (q : ℤ) ∣ (a - s * b) * (a + s * b) :=
        (hq_prime_int.dvd_or_dvd hq_prod_c1).resolve_left hq_ndvd_c1_3
      rcases hq_prime_int.dvd_or_dvd hq_prod with h1 | h2
      · refine ⟨liftPlus r', Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr'), ?_⟩
        have hspec := (crt_int_pair hM'_pos hq_pr.pos hcop r' s).choose_spec
        have hM1 : (M' : ℤ) ∣ a - liftPlus r' * b := by
          have hd : a - liftPlus r' * b = (a - r' * b) - (liftPlus r' - r') * b := by ring
          rw [hd]; exact dvd_sub hM'_lin (dvd_mul_of_dvd_left hspec.1 _)
        have hq1 : (q : ℤ) ∣ a - liftPlus r' * b := by
          have hd : a - liftPlus r' * b = (a - s * b) - (liftPlus r' - s) * b := by ring
          rw [hd]; exact dvd_sub h1 (dvd_mul_of_dvd_left hspec.2 _)
        exact hcopZ.mul_dvd hM1 hq1
      · refine ⟨liftMinus r', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr'), ?_⟩
        have hspec := (crt_int_pair hM'_pos hq_pr.pos hcop r' (-s)).choose_spec
        have hM1 : (M' : ℤ) ∣ a - liftMinus r' * b := by
          have hd : a - liftMinus r' * b = (a - r' * b) - (liftMinus r' - r') * b := by ring
          rw [hd]; exact dvd_sub hM'_lin (dvd_mul_of_dvd_left hspec.1 _)
        have hq1 : (q : ℤ) ∣ a - liftMinus r' * b := by
          have hd : a - liftMinus r' * b = (a + s * b) - (liftMinus r' - (-s)) * b := by ring
          rw [hd]; exact dvd_sub h2 (dvd_mul_of_dvd_left hspec.2 _)
        exact hcopZ.mul_dvd hM1 hq1

/- ### 3. Inclusion-Exclusion Lattice Count and Selberg Upper Sieve on `Λ(m₀, r)` -/

private lemma indicator_prime_quad_gen {c₁ c₂ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hℓc1 : ¬ ℓ ∣ c₁) (hℓc2 : ¬ ℓ ∣ c₂)
    {s : ℤ} (hs : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) (a b : ℤ) :
    (if (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 then (1 : ℝ) else 0) =
      (if (ℓ : ℤ) ∣ a - s * b then (1 : ℝ) else 0) +
      (if (ℓ : ℤ) ∣ a + s * b then (1 : ℝ) else 0) -
      (if (ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b then (1 : ℝ) else 0) := by
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hℓ_ndvd_c1_3 : ¬ (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 := fun h =>
    hℓc1 (by exact_mod_cast hℓ_int.dvd_of_dvd_pow h)
  have h2s_ndvd : ¬ (ℓ : ℤ) ∣ 2 * s := by
    intro h
    rcases hℓ_int.dvd_or_dvd h with h2 | hs0
    · have : ℓ ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have hc2_3 : (ℓ : ℤ) ∣ (c₂ : ℤ) ^ 3 := by
        have hd : (c₂ : ℤ) ^ 3 = ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) - s * ((c₁ : ℤ) ^ 3 * s) := by ring
        rw [hd]; exact dvd_sub hs (dvd_mul_of_dvd_left hs0 _)
      exact hℓc2 (by exact_mod_cast hℓ_int.dvd_of_dvd_pow hc2_3)
  have hfac : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 ↔
      (ℓ : ℤ) ∣ a - s * b ∨ (ℓ : ℤ) ∣ a + s * b := by
    have hd : (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 =
        (c₁ : ℤ) ^ 3 * ((a - s * b) * (a + s * b)) + b ^ 2 * ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) := by ring
    constructor
    · intro h
      have hprod_c1 : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ((a - s * b) * (a + s * b)) := by
        have hd' : (c₁ : ℤ) ^ 3 * ((a - s * b) * (a + s * b)) =
            ((c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2) - b ^ 2 * ((c₁ : ℤ) ^ 3 * s ^ 2 + (c₂ : ℤ) ^ 3) := by ring
        rw [hd']; exact dvd_sub h (dvd_mul_of_dvd_right hs _)
      exact hℓ_int.dvd_or_dvd ((hℓ_int.dvd_or_dvd hprod_c1).resolve_left hℓ_ndvd_c1_3)
    · intro h
      rw [hd]
      refine dvd_add ?_ (dvd_mul_of_dvd_right hs _)
      refine dvd_mul_of_dvd_right ?_ _
      rcases h with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right h2 _
  have hboth : ((ℓ : ℤ) ∣ a - s * b ∧ (ℓ : ℤ) ∣ a + s * b) ↔ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h2a : (ℓ : ℤ) ∣ 2 * a := by
        have : 2 * a = (a - s * b) + (a + s * b) := by ring
        rw [this]; exact dvd_add h1 h2
      have h2sb : (ℓ : ℤ) ∣ (2 * s) * b := by
        have : (2 * s) * b = (a + s * b) - (a - s * b) := by ring
        rw [this]; exact dvd_sub h2 h1
      have ha : (ℓ : ℤ) ∣ a := by
        rcases hℓ_int.dvd_or_dvd h2a with h2d | ha
        · have : ℓ ∣ 2 := by exact_mod_cast h2d
          have := Nat.le_of_dvd (by norm_num) this; omega
        · exact ha
      have hb : (ℓ : ℤ) ∣ b := (hℓ_int.dvd_or_dvd h2sb).resolve_left h2s_ndvd
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨dvd_sub ha (dvd_mul_of_dvd_right hb _), dvd_add ha (dvd_mul_of_dvd_right hb _)⟩
  by_cases h1 : (ℓ : ℤ) ∣ a - s * b <;> by_cases h2 : (ℓ : ℤ) ∣ a + s * b
  · have hb : (ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b := hboth.mp ⟨h1, h2⟩
    have hq : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := hfac.mpr (Or.inl h1)
    simp [hq, h1, h2, hb]
  · have hb : ¬ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) := fun h => h2 (hboth.mpr h).2
    have hq : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := hfac.mpr (Or.inl h1)
    simp [hq, h1, h2, hb]
  · have hb : ¬ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) := fun h => h1 (hboth.mpr h).1
    have hq : (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := hfac.mpr (Or.inr h2)
    simp [hq, h1, h2, hb]
  · have hb : ¬ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) := fun h => h1 (hboth.mpr h).1
    have hq : ¬ (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * a ^ 2 + (c₂ : ℤ) ^ 3 * b ^ 2 := fun h => by
      rcases hfac.mp h with ha | hb'
      · exact h1 ha
      · exact h2 hb'
    simp [hq, h1, h2, hb]

lemma lattice_congruence_count_approx_gen {c₁ c₂ m₀ : ℕ} (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hm0 : 1 ≤ m₀) {r : ℤ}
    (hr : (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3)
    {L : Finset ℕ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1)
    {d : ℕ} (hd_sf : Squarefree d) (hdL : d.primeFactors ⊆ L)
    {T : ℝ} (hT : 0 ≤ T) :
    let B := ⌊Real.sqrt T⌋₊
    let cnt := ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      fun ab => (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
        (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 ∧
        (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T).card
    |(cnt : ℝ) - (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) * fS d| ≤
      50 * (d : ℝ) * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
  intro B cnt
  set S : Finset ℕ := d.primeFactors
  have hS_info : ∀ ℓ ∈ S, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1 :=
    fun ℓ hℓ => hL ℓ (hdL hℓ)
  let s : ℕ → ℤ := fun ℓ =>
    if h : ℓ ∈ S then (exists_sqrt_neg_cube_gen (hS_info ℓ h).1 (hS_info ℓ h).2.2.1 (hS_info ℓ h).2.2.2.2.2).choose else 0
  have hs : ∀ ℓ ∈ S, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * (s ℓ) ^ 2 + (c₂ : ℤ) ^ 3 := fun ℓ hℓ => by
    dsimp only [s]; rw [dif_pos hℓ]
    exact (exists_sqrt_neg_cube_gen (hS_info ℓ hℓ).1 (hS_info ℓ hℓ).2.2.1 (hS_info ℓ hℓ).2.2.2.2.2).choose_spec
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)
  let baseSet : Finset (ℤ × ℤ) := box.filter fun ab =>
    (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧ (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T
  let w3 : Fin 3 → ℝ := fun c => if c = 2 then -1 else 1
  let E : ℕ → Fin 3 → ℤ × ℤ → Prop := fun ℓ c ab =>
    if c = 0 then (ℓ : ℤ) ∣ ab.1 - s ℓ * ab.2
    else if c = 1 then (ℓ : ℤ) ∣ ab.1 + s ℓ * ab.2
    else (ℓ : ℤ) ∣ ab.1 ∧ (ℓ : ℤ) ∣ ab.2
  have hd_prod : ∏ ℓ ∈ S, ℓ = d := Nat.prod_primeFactors_of_squarefree hd_sf
  have hpoint : ∀ ab : ℤ × ℤ,
      (if (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0) =
      ∑ σ : S → Fin 3,
        (∏ ℓ : S, w3 (σ ℓ)) *
        (if ∀ ℓ : S, E ℓ.1 (σ ℓ) ab then (1 : ℝ) else 0) := by
    intro ab
    have hd_iff : (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 ↔
        ∀ ℓ ∈ S, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 := by
      constructor
      · intro h ℓ hℓ
        exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hℓ)).trans h
      · intro hall
        rw [← hd_prod]
        have hgen : ∀ U : Finset ℕ, (∀ ℓ ∈ U, ℓ.Prime) →
            (∀ ℓ ∈ U, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2) →
            ((∏ ℓ ∈ U, ℓ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert q U' hqU ih =>
            intro hUp hUd
            rw [Finset.prod_insert hqU, Nat.cast_mul]
            have hcop : q.Coprime (∏ ℓ ∈ U', ℓ) := Nat.Coprime.prod_right fun ℓ hℓ =>
              (Nat.coprime_primes (hUp q (mem_insert_self q U')) (hUp ℓ (mem_insert_of_mem hℓ))).mpr
                fun heq => hqU (heq ▸ hℓ)
            exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
              (hUd q (mem_insert_self q U'))
              (ih (fun ℓ hℓ => hUp ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ => hUd ℓ (mem_insert_of_mem hℓ)))
        exact hgen S (fun ℓ hℓ => (hS_info ℓ hℓ).1) hall
    have hprod_ind : (if (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0) =
        ∏ ℓ ∈ S, (if (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0) := by
      by_cases hdvd : (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2
      · rw [if_pos hdvd]; symm
        exact Finset.prod_eq_one fun ℓ hℓ => if_pos (hd_iff.mp hdvd ℓ hℓ)
      · rw [if_neg hdvd]
        have hex : ∃ ℓ ∈ S, ¬ (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 := by
          by_contra hall; push Not at hall; exact hdvd (hd_iff.mpr hall)
        obtain ⟨ℓ, hℓS, hℓn⟩ := hex
        symm
        exact Finset.prod_eq_zero hℓS (if_neg hℓn)
    rw [hprod_ind]
    have hfactor : ∀ ℓ ∈ S,
        (if (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0) =
        ∑ c : Fin 3, w3 c * (if E ℓ c ab then (1 : ℝ) else 0) := by
      intro ℓ hℓ
      have hi := hS_info ℓ hℓ
      rw [indicator_prime_quad_gen hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hs ℓ hℓ) ab.1 ab.2]
      rw [Fin.sum_univ_three]
      simp only [w3, E, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, neg_one_mul]
      ring
    calc ∏ ℓ ∈ S, (if (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0)
        = ∏ ℓ ∈ S, ∑ c : Fin 3, w3 c * (if E ℓ c ab then (1 : ℝ) else 0) :=
          Finset.prod_congr rfl hfactor
      _ = ∏ ℓ : S, ∑ c : Fin 3, w3 c * (if E ℓ.1 c ab then (1 : ℝ) else 0) :=
          (Finset.prod_coe_sort S _).symm
      _ = ∑ σ : S → Fin 3, ∏ ℓ : S, (w3 (σ ℓ) * (if E ℓ.1 (σ ℓ) ab then (1 : ℝ) else 0)) :=
          Fintype.prod_sum _
      _ = ∑ σ : S → Fin 3, (∏ ℓ : S, w3 (σ ℓ)) * (if ∀ ℓ : S, E ℓ.1 (σ ℓ) ab then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib]
          congr 1
          by_cases hall : ∀ ℓ : S, E ℓ.1 (σ ℓ) ab
          · rw [if_pos hall]; exact Finset.prod_eq_one fun ℓ _ => if_pos (hall ℓ)
          · rw [if_neg hall]
            push Not at hall; obtain ⟨ℓ, hℓ⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (if_neg hℓ)
  have hcnt_eq : (cnt : ℝ) =
      ∑ σ : S → Fin 3,
        (∏ ℓ : S, w3 (σ ℓ)) *
        ((baseSet.filter fun ab => ∀ ℓ : S, E ℓ.1 (σ ℓ) ab).card : ℝ) := by
    have h1 : (cnt : ℝ) = ∑ ab ∈ baseSet,
        if (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : baseSet.filter (fun ab => (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2) =
          box.filter (fun ab => (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
            (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 ∧
            (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T) := by
        ext ab; simp only [baseSet, mem_filter]; tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_congr rfl fun ab _ => hpoint ab, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter]; simp
  let mainTerm : (S → Fin 3) → ℝ := fun σ =>
    (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
      ∏ ℓ : S, (if σ ℓ = 2 then (-1 : ℝ) / ((ℓ.1 : ℝ) ^ 2) else 1 / (ℓ.1 : ℝ))
  have hmain_sum : ∑ σ : S → Fin 3, mainTerm σ =
      (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) * fS d := by
    simp only [mainTerm, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (ℓ : S) (c : Fin 3) =>
      if c = 2 then (-1 : ℝ) / ((ℓ.1 : ℝ) ^ 2) else 1 / (ℓ.1 : ℝ))]
    unfold fS
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Fin.sum_univ_three]
    have hℓ_ne : (ℓ.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_info ℓ.1 ℓ.2).1.ne_zero
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hℓ_ne]; ring
  have hsigma_approx : ∀ σ : S → Fin 3,
      |(∏ ℓ : S, w3 (σ ℓ)) *
        ((baseSet.filter fun ab => ∀ ℓ : S, E ℓ.1 (σ ℓ) ab).card : ℝ) - mainTerm σ| ≤
      50 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
    intro σ
    set G : Finset ℕ := (Finset.univ.filter fun ℓ : S => σ ℓ = 2).image Subtype.val
    set H : Finset ℕ := (Finset.univ.filter fun ℓ : S => σ ℓ ≠ 2).image Subtype.val
    set g : ℕ := ∏ ℓ ∈ G, ℓ
    set h : ℕ := ∏ ℓ ∈ H, ℓ
    have hG_sub : G ⊆ S := by
      intro x hx; obtain ⟨⟨ℓ, hℓ⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hℓ
    have hH_sub : H ⊆ S := by
      intro x hx; obtain ⟨⟨ℓ, hℓ⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hℓ
    have hg_pos : 0 < g := Finset.prod_pos fun ℓ hℓ => (hS_info ℓ (hG_sub hℓ)).1.pos
    have hh_pos : 0 < h := Finset.prod_pos fun ℓ hℓ => (hS_info ℓ (hH_sub hℓ)).1.pos
    have hGH_disj : Disjoint G H := by
      rw [Finset.disjoint_left]
      intro x hxG hxH
      obtain ⟨⟨ℓ₁, hℓ1⟩, hf1, rfl⟩ := Finset.mem_image.mp hxG
      obtain ⟨⟨ℓ₂, hℓ2⟩, hf2, heq⟩ := Finset.mem_image.mp hxH
      dsimp only at heq; subst heq
      exact (mem_filter.mp hf2).2 (mem_filter.mp hf1).2
    let sH : ℕ → ℤ := fun ℓ => if hℓ : ℓ ∈ S then (if σ ⟨ℓ, hℓ⟩ = 0 then s ℓ else -s ℓ) else 0
    have hsH : ∀ ℓ ∈ H, (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * (sH ℓ) ^ 2 + (c₂ : ℤ) ^ 3 := fun ℓ hℓ => by
      have hℓS := hH_sub hℓ
      dsimp only [sH]; rw [dif_pos hℓS]
      split_ifs <;> simpa using hs ℓ hℓS
    obtain ⟨R, hR_m0, hR_H, hR_sq⟩ := crt_system_primes_gen hm0 hr H
      (fun ℓ hℓ => ⟨(hS_info ℓ (hH_sub hℓ)).1, (hS_info ℓ (hH_sub hℓ)).2.2.2.2.1⟩) sH hsH
    set T' : ℝ := T / ((g : ℝ) ^ 2)
    have hT' : 0 ≤ T' := by positivity
    set B' := ⌊Real.sqrt T'⌋₊
    let N' := ((Finset.Icc (-(B' : ℤ)) (B' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)).filter
      fun ab => ((m₀ * h : ℕ) : ℤ) ∣ ab.1 - R * ab.2 ∧
        (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T').card
    have hcop_g_m0h : g.Coprime (m₀ * h) := by
      refine Nat.Coprime.prod_left fun ℓ hℓ => ?_
      have hi := hS_info ℓ (hG_sub hℓ)
      refine Nat.Coprime.mul_right (hi.1.coprime_iff_not_dvd.mpr hi.2.2.2.2.1) ?_
      exact Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hi.1 (hS_info q (hH_sub hq)).1).mpr fun heq =>
          Finset.disjoint_left.mp hGH_disj hℓ (heq ▸ hq)
    have hc1_3 : (1 : ℝ) ≤ (c₁ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hc1)
    have hc2_3 : (1 : ℝ) ≤ (c₂ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hc2)
    have hcard_eq : (baseSet.filter fun ab => ∀ ℓ : S, E ℓ.1 (σ ℓ) ab).card = N' := by
      symm
      refine Finset.card_bij (fun ab _ => ((g : ℤ) * ab.1, (g : ℤ) * ab.2)) ?_ ?_ ?_
      · intro ⟨a', b'⟩ hab'
        have hm' := mem_filter.mp hab'
        have hdvd' := hm'.2.1
        have hell' := hm'.2.2
        have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have hell : (c₁ : ℝ) ^ 3 * (((g : ℤ) * a' : ℤ) : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (((g : ℤ) * b' : ℤ) : ℝ) ^ 2 ≤ T := by
          push_cast
          have h1 : (c₁ : ℝ) ^ 3 * ((g : ℝ) * (a' : ℝ)) ^ 2 + (c₂ : ℝ) ^ 3 * ((g : ℝ) * (b' : ℝ)) ^ 2 =
              (g : ℝ) ^ 2 * ((c₁ : ℝ) ^ 3 * (a' : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b' : ℝ) ^ 2) := by ring
          rw [h1]
          have := (le_div_iff₀ (sq_pos_of_pos hgR_pos)).mp hell'
          linarith
        have hbox : ((g : ℤ) * a', (g : ℤ) * b') ∈ box := by
          simp only [box, Finset.mem_product, Finset.mem_Icc]
          constructor
          · have ha_abs : |(((g : ℤ) * a' : ℤ) : ℝ)| ≤ Real.sqrt T := by
              have hsq : (((g : ℤ) * a' : ℤ) : ℝ) ^ 2 ≤ T := by
                nlinarith [sq_nonneg (((g : ℤ) * a' : ℤ) : ℝ), sq_nonneg (((g : ℤ) * b' : ℤ) : ℝ)]
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
            have hnat : ((g : ℤ) * a').natAbs ≤ B := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact ha_abs)
            constructor <;> omega
          · have hb_abs : |(((g : ℤ) * b' : ℤ) : ℝ)| ≤ Real.sqrt T := by
              have hsq : (((g : ℤ) * b' : ℤ) : ℝ) ^ 2 ≤ T := by
                nlinarith [sq_nonneg (((g : ℤ) * a' : ℤ) : ℝ), sq_nonneg (((g : ℤ) * b' : ℤ) : ℝ)]
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
            have hnat : ((g : ℤ) * b').natAbs ≤ B := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact hb_abs)
            constructor <;> omega
        have hm0_dvd : (m₀ : ℤ) ∣ (g : ℤ) * a' - r * ((g : ℤ) * b') := by
          have h1 : (m₀ : ℤ) ∣ a' - R * b' := (by exact_mod_cast dvd_mul_right m₀ h : (m₀ : ℤ) ∣ ((m₀ * h : ℕ) : ℤ)).trans hdvd'
          have h2 : (m₀ : ℤ) ∣ a' - r * b' := by
            have hd : a' - r * b' = (a' - R * b') + (R - r) * b' := by ring
            rw [hd]; exact dvd_add h1 (dvd_mul_of_dvd_left hR_m0 _)
          have h3 : (g : ℤ) * a' - r * ((g : ℤ) * b') = (g : ℤ) * (a' - r * b') := by ring
          rw [h3]; exact dvd_mul_of_dvd_right h2 _
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbox, hm0_dvd, hell⟩, fun ⟨ℓ, hℓS⟩ => ?_⟩
        dsimp only [E]
        by_cases hc2 : σ ⟨ℓ, hℓS⟩ = 2
        · have hℓG : ℓ ∈ G := Finset.mem_image.mpr ⟨⟨ℓ, hℓS⟩, mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩, rfl⟩
          have hℓg : (ℓ : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hℓG)
          simp only [hc2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          exact ⟨dvd_mul_of_dvd_left hℓg _, dvd_mul_of_dvd_left hℓg _⟩
        · have hℓH : ℓ ∈ H := Finset.mem_image.mpr ⟨⟨ℓ, hℓS⟩, mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩, rfl⟩
          have hℓmh : (ℓ : ℤ) ∣ ((m₀ * h : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr ((Finset.dvd_prod_of_mem _ hℓH).trans (dvd_mul_left _ m₀))
          have h1 : (ℓ : ℤ) ∣ a' - R * b' := hℓmh.trans hdvd'
          have h2 : (ℓ : ℤ) ∣ a' - sH ℓ * b' := by
            have hd : a' - sH ℓ * b' = (a' - R * b') + (R - sH ℓ) * b' := by ring
            rw [hd]; exact dvd_add h1 (dvd_mul_of_dvd_left (hR_H ℓ hℓH) _)
          have h3 : (ℓ : ℤ) ∣ (g : ℤ) * a' - sH ℓ * ((g : ℤ) * b') := by
            have : (g : ℤ) * a' - sH ℓ * ((g : ℤ) * b') = (g : ℤ) * (a' - sH ℓ * b') := by ring
            rw [this]; exact dvd_mul_of_dvd_right h2 _
          by_cases hc0 : σ ⟨ℓ, hℓS⟩ = 0
          · simp only [hc0, ↓reduceIte]
            have hsH_eq : sH ℓ = s ℓ := by dsimp only [sH]; rw [dif_pos hℓS, if_pos hc0]
            rwa [hsH_eq] at h3
          · have hc1' : σ ⟨ℓ, hℓS⟩ = 1 := by
              apply Fin.ext
              have hlt := (σ ⟨ℓ, hℓS⟩).isLt
              have hne0 : (σ ⟨ℓ, hℓS⟩).val ≠ 0 := fun h0 => hc0 (Fin.ext h0)
              have hne2 : (σ ⟨ℓ, hℓS⟩).val ≠ 2 := fun h2 => hc2 (Fin.ext h2)
              omega
            simp only [hc1', Fin.isValue, Fin.reduceEq, ↓reduceIte]
            have hsH_eq : sH ℓ = -s ℓ := by dsimp only [sH]; rw [dif_pos hℓS, if_neg hc0]
            rw [hsH_eq] at h3
            simpa [sub_neg_eq_add] using h3
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
        have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        exact Prod.ext (mul_left_cancel₀ hgne h1) (mul_left_cancel₀ hgne h2)
      · intro ⟨a, b⟩ hab
        have h1 := mem_filter.mp hab
        have hbase := mem_filter.mp h1.1
        have hE := h1.2
        have hga : (g : ℤ) ∣ a := by
          have hall : ∀ ℓ ∈ G, (ℓ : ℤ) ∣ a := fun ℓ hℓ => by
            obtain ⟨⟨ℓ', hℓ'⟩, hf, rfl⟩ := Finset.mem_image.mp hℓ
            have hcond := hE ⟨ℓ', hℓ'⟩
            have hc2' : σ ⟨ℓ', hℓ'⟩ = 2 := (mem_filter.mp hf).2
            simp only [E, hc2', Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcond
            exact hcond.1
          have hgen : ∀ U : Finset ℕ, (∀ ℓ ∈ U, ℓ.Prime) → (∀ ℓ ∈ U, (ℓ : ℤ) ∣ a) → ((∏ ℓ ∈ U, ℓ : ℕ) : ℤ) ∣ a := by
            intro U; induction U using Finset.induction_on with
            | empty => intro _ _; simp
            | @insert q U' hqU ih =>
              intro hUp hUd; rw [Finset.prod_insert hqU, Nat.cast_mul]
              have hcop : q.Coprime (∏ ℓ ∈ U', ℓ) := Nat.Coprime.prod_right fun ℓ hℓ =>
                (Nat.coprime_primes (hUp q (mem_insert_self q U')) (hUp ℓ (mem_insert_of_mem hℓ))).mpr
                  fun heq => hqU (heq ▸ hℓ)
              exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (hUd q (mem_insert_self q U'))
                (ih (fun ℓ hℓ => hUp ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ => hUd ℓ (mem_insert_of_mem hℓ)))
          exact hgen G (fun ℓ hℓ => (hS_info ℓ (hG_sub hℓ)).1) hall
        have hgb : (g : ℤ) ∣ b := by
          have hall : ∀ ℓ ∈ G, (ℓ : ℤ) ∣ b := fun ℓ hℓ => by
            obtain ⟨⟨ℓ', hℓ'⟩, hf, rfl⟩ := Finset.mem_image.mp hℓ
            have hcond := hE ⟨ℓ', hℓ'⟩
            have hc2' : σ ⟨ℓ', hℓ'⟩ = 2 := (mem_filter.mp hf).2
            simp only [E, hc2', Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcond
            exact hcond.2
          have hgen : ∀ U : Finset ℕ, (∀ ℓ ∈ U, ℓ.Prime) → (∀ ℓ ∈ U, (ℓ : ℤ) ∣ b) → ((∏ ℓ ∈ U, ℓ : ℕ) : ℤ) ∣ b := by
            intro U; induction U using Finset.induction_on with
            | empty => intro _ _; simp
            | @insert q U' hqU ih =>
              intro hUp hUd; rw [Finset.prod_insert hqU, Nat.cast_mul]
              have hcop : q.Coprime (∏ ℓ ∈ U', ℓ) := Nat.Coprime.prod_right fun ℓ hℓ =>
                (Nat.coprime_primes (hUp q (mem_insert_self q U')) (hUp ℓ (mem_insert_of_mem hℓ))).mpr
                  fun heq => hqU (heq ▸ hℓ)
              exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (hUd q (mem_insert_self q U'))
                (ih (fun ℓ hℓ => hUp ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ => hUd ℓ (mem_insert_of_mem hℓ)))
          exact hgen G (fun ℓ hℓ => (hS_info ℓ (hG_sub hℓ)).1) hall
        obtain ⟨a', rfl⟩ := hga
        obtain ⟨b', rfl⟩ := hgb
        have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have hell' : (c₁ : ℝ) ^ 3 * (a' : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (b' : ℝ) ^ 2 ≤ T' := by
          rw [le_div_iff₀ (sq_pos_of_pos hgR_pos)]
          have h2 := hbase.2.2
          push_cast at h2
          linarith
        have hbox' : (a', b') ∈ Finset.Icc (-(B' : ℤ)) (B' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ) := by
          simp only [Finset.mem_product, Finset.mem_Icc]
          constructor
          · have ha_abs : |(a' : ℝ)| ≤ Real.sqrt T' := by
              have hsq : (a' : ℝ) ^ 2 ≤ T' := by nlinarith [sq_nonneg (a' : ℝ), sq_nonneg (b' : ℝ)]
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
            have hnat : a'.natAbs ≤ B' := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact ha_abs)
            constructor <;> omega
          · have hb_abs : |(b' : ℝ)| ≤ Real.sqrt T' := by
              have hsq : (b' : ℝ) ^ 2 ≤ T' := by nlinarith [sq_nonneg (a' : ℝ), sq_nonneg (b' : ℝ)]
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
            have hnat : b'.natAbs ≤ B' := Nat.le_floor (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact hb_abs)
            constructor <;> omega
        have hdvd_mh : ((m₀ * h : ℕ) : ℤ) ∣ a' - R * b' := by
          have hg_mul : ((m₀ * h : ℕ) : ℤ) ∣ (g : ℤ) * (a' - R * b') := by
            rw [Nat.cast_mul]
            have hcop_mh : m₀.Coprime h := Nat.Coprime.prod_right fun ℓ hℓ =>
              ((hS_info ℓ (hH_sub hℓ)).1.coprime_iff_not_dvd.mpr (hS_info ℓ (hH_sub hℓ)).2.2.2.2.1).symm
            refine (Nat.isCoprime_iff_coprime.mpr hcop_mh).mul_dvd ?_ ?_
            · have hm0_d : (m₀ : ℤ) ∣ (g : ℤ) * a' - r * ((g : ℤ) * b') := hbase.2.1
              have hd : (g : ℤ) * (a' - R * b') = ((g : ℤ) * a' - r * ((g : ℤ) * b')) - (g : ℤ) * (R - r) * b' := by ring
              rw [hd]; exact dvd_sub hm0_d (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hR_m0 _) _)
            · have hgen : ∀ U : Finset ℕ, U ⊆ H →
                  ((∏ ℓ ∈ U, ℓ : ℕ) : ℤ) ∣ (g : ℤ) * (a' - R * b') := by
                intro U; induction U using Finset.induction_on with
                | empty => intro _; simp
                | @insert q U' hqU ih =>
                  intro hUH; rw [Finset.prod_insert hqU, Nat.cast_mul]
                  have hqH := hUH (mem_insert_self q U')
                  have hcopq : q.Coprime (∏ ℓ ∈ U', ℓ) := Nat.Coprime.prod_right fun ℓ hℓ =>
                    (Nat.coprime_primes (hS_info q (hH_sub hqH)).1
                      (hS_info ℓ (hH_sub (hUH (mem_insert_of_mem hℓ)))).1).mpr fun heq => hqU (heq ▸ hℓ)
                  refine (Nat.isCoprime_iff_coprime.mpr hcopq).mul_dvd ?_ (ih fun ℓ hℓ => hUH (mem_insert_of_mem hℓ))
                  obtain ⟨⟨q', hq'⟩, hf, heq⟩ := Finset.mem_image.mp hqH
                  dsimp only at heq; subst heq
                  have hc2' : σ ⟨q', hq'⟩ ≠ 2 := (mem_filter.mp hf).2
                  have hcond := hE ⟨q', hq'⟩
                  have hlin : (q' : ℤ) ∣ (g : ℤ) * a' - sH q' * ((g : ℤ) * b') := by
                    by_cases hc0 : σ ⟨q', hq'⟩ = 0
                    · simp only [E, hc0, ↓reduceIte] at hcond
                      have hsH_eq : sH q' = s q' := by dsimp only [sH]; rw [dif_pos hq', if_pos hc0]
                      rwa [hsH_eq]
                    · have hc1' : σ ⟨q', hq'⟩ = 1 := by
                        apply Fin.ext
                        have hlt := (σ ⟨q', hq'⟩).isLt
                        have hne0 : (σ ⟨q', hq'⟩).val ≠ 0 := fun h0 => hc0 (Fin.ext h0)
                        have hne2 : (σ ⟨q', hq'⟩).val ≠ 2 := fun h2 => hc2' (Fin.ext h2)
                        omega
                      simp only [E, hc1', Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcond
                      have hsH_eq : sH q' = -s q' := by dsimp only [sH]; rw [dif_pos hq', if_neg hc0]
                      rw [hsH_eq]; simpa [sub_neg_eq_add] using hcond
                  have hd : (q' : ℤ) ∣ (g : ℤ) * (a' - R * b') := by
                    have hrew : (g : ℤ) * (a' - R * b') =
                        ((g : ℤ) * a' - sH q' * ((g : ℤ) * b')) - (g : ℤ) * (R - sH q') * b' := by ring
                    rw [hrew]; exact dvd_sub hlin (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hR_H q' hqH) _) _)
                  exact hd
              exact hgen H (Subset.refl H)
          exact (Nat.isCoprime_iff_coprime.mpr hcop_g_m0h.symm).dvd_of_dvd_mul_left hg_mul
        exact ⟨(a', b'), mem_filter.mpr ⟨hbox', hdvd_mh, hell'⟩, rfl⟩
    rw [hcard_eq]
    have hlat := lattice_ellipse_count_approx_gen c₁ c₂ (m₀ * h) R T' hc1 hc2 (Nat.mul_pos hm0 hh_pos) hT' hR_sq
    have hmain_eq : mainTerm σ =
        (∏ ℓ : S, w3 (σ ℓ)) *
        (Real.pi * T' / (((m₀ * h : ℕ) : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      dsimp only [mainTerm, T']
      have hprod_w : (∏ ℓ : S, (if σ ℓ = 2 then (-1 : ℝ) / ((ℓ.1 : ℝ) ^ 2) else 1 / (ℓ.1 : ℝ))) =
          (∏ ℓ : S, w3 (σ ℓ)) / ((g : ℝ) ^ 2 * (h : ℝ)) := by
        have hg_eq : (g : ℝ) = ∏ ℓ ∈ Finset.univ.filter (fun ℓ : S => σ ℓ = 2), (ℓ.1 : ℝ) := by
          dsimp only [g]; rw [Nat.cast_prod, Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        have hh_eq : (h : ℝ) = ∏ ℓ ∈ Finset.univ.filter (fun ℓ : S => σ ℓ ≠ 2), (ℓ.1 : ℝ) := by
          dsimp only [h]; rw [Nat.cast_prod, Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        have h1 : (∏ ℓ : S, (if σ ℓ = 2 then (-1 : ℝ) / ((ℓ.1 : ℝ) ^ 2) else 1 / (ℓ.1 : ℝ))) =
            (∏ ℓ : S, w3 (σ ℓ)) /
            (∏ ℓ : S, (if σ ℓ = 2 then ((ℓ.1 : ℝ) ^ 2) else (ℓ.1 : ℝ))) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun ℓ _ => by dsimp only [w3]; split_ifs <;> rfl
        rw [h1]; congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : S => σ ℓ = 2)]
        rw [hg_eq, hh_eq, ← Finset.prod_pow]
        congr 1
        · refine Finset.prod_congr rfl fun ℓ hℓ => by rw [if_pos (mem_filter.mp hℓ).2]
        · refine Finset.prod_congr rfl fun ℓ hℓ => by rw [if_neg (mem_filter.mp hℓ).2]
      rw [hprod_w, Nat.cast_mul m₀ h]; ring
    rw [hmain_eq, ← mul_sub, abs_mul]
    have hw_abs : |∏ ℓ : S, w3 (σ ℓ)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun ℓ _ => by dsimp only [w3]; split_ifs <;> norm_num
    rw [hw_abs, one_mul]
    have hsqrt_le : Real.sqrt (T' / ((m₀ * h : ℕ) : ℝ)) ≤ Real.sqrt (T / (m₀ : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      dsimp only [T']
      rw [div_div, Nat.cast_mul]
      have hm0R : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
      have hgh1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (h : ℝ) := by
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
        nlinarith
      exact div_le_div_of_nonneg_left hT hm0R (by nlinarith)
    linarith
  rw [hcnt_eq, ← hmain_sum, ← Finset.sum_sub_distrib]
  have h3_le_d : (3 : ℝ) ^ S.card ≤ (d : ℝ) := by
    rw [← hd_prod, Nat.cast_prod]
    calc (3 : ℝ) ^ S.card = ∏ _ℓ ∈ S, (3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ ℓ ∈ S, (ℓ : ℝ) := Finset.prod_le_prod (fun _ _ => by norm_num) fun ℓ hℓ =>
          by exact_mod_cast (hS_info ℓ hℓ).2.1
  have hcard_pi : (Fintype.card (S → Fin 3) : ℝ) = (3 : ℝ) ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]; push_cast; rfl
  calc |∑ σ : S → Fin 3,
          ((∏ ℓ : S, w3 (σ ℓ)) *
            ((baseSet.filter fun ab => ∀ ℓ : S, E ℓ.1 (σ ℓ) ab).card : ℝ) - mainTerm σ)|
      ≤ ∑ σ : S → Fin 3,
          |(∏ ℓ : S, w3 (σ ℓ)) *
            ((baseSet.filter fun ab => ∀ ℓ : S, E ℓ.1 (σ ℓ) ab).card : ℝ) - mainTerm σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : S → Fin 3, (50 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) :=
        Finset.sum_le_sum fun σ _ => hsigma_approx σ
    _ = (3 : ℝ) ^ S.card * (50 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_pi]
    _ ≤ (d : ℝ) * (50 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_right h3_le_d (by positivity)
    _ = 50 * (d : ℝ) * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by ring

lemma selberg_lattice_upper_gen {c₁ c₂ m₀ : ℕ} (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hm0 : 1 ≤ m₀) {r : ℤ}
    (hr : (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * r ^ 2 + (c₂ : ℤ) ^ 3)
    {L : Finset ℕ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1)
    {T : ℝ} (hT : 0 ≤ T) {D : ℕ} (hD : 1 ≤ D) :
    let U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    let SD : ℝ := ∑ e ∈ U, gS e
    let B := ⌊Real.sqrt T⌋₊
    let sifted := ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      fun ab => (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
        (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T ∧
        ∀ ℓ ∈ L, ¬ (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2)
    (sifted.card : ℝ) ≤
      (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
      50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
  intro U SD B sifted
  have hL3 : ∀ ℓ ∈ L, 3 ≤ ℓ := fun ℓ hℓ => (hL ℓ hℓ).2.1
  obtain ⟨hSD_pos, hlam1, hlam_le, hdiag⟩ := selberg_diag_and_lam hL3 hD
  let lam : ℕ → ℝ := fun d => (muS d / (fS d * SD)) * ∑ e ∈ U.filter (fun e => d ∣ e), gS e
  have h1U : 1 ∈ U := mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD⟩, squarefree_one, by simp⟩
  let baseSet := (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun ab =>
    (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧ (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T
  have hcard_le : (sifted.card : ℝ) ≤
      ∑ ab ∈ baseSet, (∑ d ∈ U.filter (fun d : ℕ => (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2), lam d) ^ 2 := by
    have h1 : (sifted.card : ℝ) = ∑ ab ∈ baseSet, if ab ∈ sifted then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have : baseSet.filter (fun ab => ab ∈ sifted) = sifted := by
        ext ab; simp only [mem_filter, baseSet, sifted]; tauto
      rw [this]; simp
    rw [h1]
    refine Finset.sum_le_sum fun ab _ => ?_
    by_cases hs : ab ∈ sifted
    · rw [if_pos hs]
      have hfilt : U.filter (fun d : ℕ => (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2) = {1} := by
        ext d; simp only [mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdU, hdvd⟩
          by_contra hd1
          have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp (mem_filter.mp hdU).1).1; omega
          obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hd1
          have hℓL : ℓ ∈ L := (mem_filter.mp hdU).2.2 (Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, hd_pos.ne'⟩)
          exact (mem_filter.mp hs).2.2.2 ℓ hℓL ((Int.natCast_dvd_natCast.mpr hℓd).trans hdvd)
        · rintro rfl; exact ⟨h1U, by simp⟩
      rw [hfilt, Finset.sum_singleton]
      have hlam1' : lam 1 = 1 := hlam1
      rw [hlam1']; norm_num
    · rw [if_neg hs]; positivity
  have hexpand : ∑ ab ∈ baseSet,
        (∑ d ∈ U.filter (fun d : ℕ => (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2), lam d) ^ 2 =
      ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        ((baseSet.filter fun ab => ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2).card : ℝ) := by
    have hinner : ∀ ab ∈ baseSet,
        (∑ d ∈ U.filter (fun d : ℕ => (d : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2), lam d) ^ 2 =
        ∑ d₁ ∈ U, ∑ d₂ ∈ U,
          if ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 then lam d₁ * lam d₂ else 0 := by
      intro ab _
      rw [sq, Finset.sum_mul]
      conv_lhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : (d₁ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2
      · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : (d₂ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2
        · rw [if_pos h2, if_pos (Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)))]
        · rw [if_neg h2, if_neg fun hlcm => h2 ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right d₁ d₂)).trans hlcm)]
      · rw [if_neg h1]; symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [if_neg fun hlcm => h1 ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left d₁ d₂)).trans hlcm)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter]; simp [mul_comm]
  set X : ℝ := Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  have hmain_err : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        ((baseSet.filter fun ab => ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2).card : ℝ) ≤
      X / SD + 50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
    have hsplit : ∀ d₁ ∈ U, ∀ d₂ ∈ U,
        lam d₁ * lam d₂ *
          ((baseSet.filter fun ab => ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2).card : ℝ) ≤
        lam d₁ * lam d₂ * (X * fS (d₁.lcm d₂)) +
          50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨h1_icc, h1_sf, h1_sub⟩ := mem_filter.mp hd₁
      obtain ⟨h2_icc, h2_sf, h2_sub⟩ := mem_filter.mp hd₂
      have h1_pos : 0 < d₁ := (Finset.mem_Icc.mp h1_icc).1
      have h2_pos : 0 < d₂ := (Finset.mem_Icc.mp h2_icc).1
      have h1_le : d₁ ≤ D := (Finset.mem_Icc.mp h1_icc).2
      have h2_le : d₂ ≤ D := (Finset.mem_Icc.mp h2_icc).2
      have hlcm_sf : Squarefree (d₁.lcm d₂) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hqp hq2
        have hq2' : q ^ 2 ∣ d₁.lcm d₂ := by simpa [sq] using hq2
        have h12 : q ^ 2 ∣ d₁ ∨ q ^ 2 ∣ d₂ := by
          have := (Nat.Prime.pow_dvd_iff_le_factorization hqp (Nat.lcm_ne_zero h1_pos.ne' h2_pos.ne')).mp hq2'
          rw [Nat.factorization_lcm h1_pos.ne' h2_pos.ne', Finsupp.sup_apply] at this
          rcases le_max_iff.mp this with h | h
          · exact Or.inl ((Nat.Prime.pow_dvd_iff_le_factorization hqp h1_pos.ne').mpr h)
          · exact Or.inr ((Nat.Prime.pow_dvd_iff_le_factorization hqp h2_pos.ne').mpr h)
        rcases h12 with h | h
        · exact absurd (Nat.squarefree_iff_prime_squarefree.mp h1_sf q hqp (by simpa [sq] using h)) id
        · exact absurd (Nat.squarefree_iff_prime_squarefree.mp h2_sf q hqp (by simpa [sq] using h)) id
      have hlcm_sub : (d₁.lcm d₂).primeFactors ⊆ L := by
        rw [primeFactors_lcm h1_pos.ne' h2_pos.ne']; exact Finset.union_subset h1_sub h2_sub
      have happrox := lattice_congruence_count_approx_gen hc1 hc2 hm0 hr hL hlcm_sf hlcm_sub hT
      have hfilt_eq : baseSet.filter (fun ab => ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2) =
          (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
            (fun ab => (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
              ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 ∧
              (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T) := by
        ext ab; simp only [baseSet, mem_filter]; tauto
      rw [hfilt_eq]
      have hlcm_le : ((d₁.lcm d₂ : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
        have h1 : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos h1_pos h2_pos) (Nat.lcm_dvd_mul d₁ d₂)
        have h2 : d₁ * d₂ ≤ D * D := Nat.mul_le_mul h1_le h2_le
        have h3 : (d₁.lcm d₂ : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        push_cast at h3; linarith
      have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
        rw [abs_mul]
        calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul (hlam_le d₁ hd₁) (hlam_le d₂ hd₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      set cnt := ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
        fun ab => (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
          ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2 ∧
          (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T).card
      have hdiff : |lam d₁ * lam d₂ * ((cnt : ℝ) - X * fS (d₁.lcm d₂))| ≤
          50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
        rw [abs_mul]
        calc |lam d₁ * lam d₂| * |(cnt : ℝ) - X * fS (d₁.lcm d₂)|
            ≤ 1 * (50 * ((d₁.lcm d₂ : ℕ) : ℝ) * (Real.sqrt (T / (m₀ : ℝ)) + 1)) :=
              mul_le_mul hlam_prod happrox (abs_nonneg _) zero_le_one
          _ ≤ 50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
              rw [one_mul]; nlinarith [Real.sqrt_nonneg (T / (m₀ : ℝ))]
      have := le_of_abs_le hdiff
      linarith
    have hU_card : (U.card : ℝ) ≤ (D : ℝ) := by
      have hsub : U ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : U.card ≤ D)
    calc ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
            ((baseSet.filter fun ab => ((d₁.lcm d₂ : ℕ) : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2).card : ℝ)
        ≤ ∑ d₁ ∈ U, ∑ d₂ ∈ U, (lam d₁ * lam d₂ * (X * fS (d₁.lcm d₂)) +
            50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hsplit d₁ hd₁ d₂ hd₂
      _ = X * (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂)) +
          (U.card : ℝ) * (U.card : ℝ) * (50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => by ring
          · ring
      _ = X / SD + (U.card : ℝ) * (U.card : ℝ) * (50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by
          have hdiag' : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂) = SD⁻¹ := hdiag
          rw [hdiag', ← div_eq_mul_inv]
      _ ≤ X / SD + 50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by
          have hsq : (U.card : ℝ) * (U.card : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
          have hfac : 0 ≤ 50 * (D : ℝ) ^ 2 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hsq hfac
          linarith
  linarith

theorem selberg_quad_upper_gen {c₁ c₂ m₀ : ℕ} (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hm0_pos : 1 ≤ m₀) (hm0_sf : Squarefree m₀)
    (hm0_c1 : ∀ q ∈ m₀.primeFactors, ¬ q ∣ c₁)
    (hm0_J : ∀ q ∈ m₀.primeFactors, J((-(c₁ * c₂ : ℤ)) | q) = 1)
    {L : Finset ℕ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1)
    {T : ℝ} (hT : 0 ≤ T) {D : ℕ} (hD : 1 ≤ D) :
    let U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    let SD : ℝ := ∑ e ∈ U, gS e
    let B := ⌊Real.sqrt T⌋₊
    let S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab =>
      m₀ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3 ∧
      (ab.1 : ℝ) ^ 2 * (c₁ : ℝ) ^ 3 + (ab.2 : ℝ) ^ 2 * (c₂ : ℝ) ^ 3 ≤ T ∧
      ∀ ℓ ∈ L, ¬ ℓ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3
    (S.card : ℝ) ≤ (2 : ℝ) ^ m₀.primeFactors.card *
      ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
        50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by
  intro U SD B S
  obtain ⟨Rset, hRcard, hRsq, hRcov⟩ := exists_root_set_gen hm0_sf hm0_c1 hm0_J
  let siftedZ : ℤ → Finset (ℤ × ℤ) := fun r =>
    (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun ab =>
      (m₀ : ℤ) ∣ ab.1 - r * ab.2 ∧
      (c₁ : ℝ) ^ 3 * (ab.1 : ℝ) ^ 2 + (c₂ : ℝ) ^ 3 * (ab.2 : ℝ) ^ 2 ≤ T ∧
      ∀ ℓ ∈ L, ¬ (ℓ : ℤ) ∣ (c₁ : ℤ) ^ 3 * ab.1 ^ 2 + (c₂ : ℤ) ^ 3 * ab.2 ^ 2
  have hsub : S.image (fun ab : ℕ × ℕ => ((ab.1 : ℤ), (ab.2 : ℤ))) ⊆ Rset.biUnion siftedZ := by
    intro xy hxy
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hxy
    have hm := mem_filter.mp hab
    have hbox := Finset.mem_product.mp hm.1
    have hdvdZ : (m₀ : ℤ) ∣ (c₁ : ℤ) ^ 3 * (a : ℤ) ^ 2 + (c₂ : ℤ) ^ 3 * (b : ℤ) ^ 2 := by
      have h1 : (m₀ : ℤ) ∣ (a : ℤ) ^ 2 * (c₁ : ℤ) ^ 3 + (b : ℤ) ^ 2 * (c₂ : ℤ) ^ 3 := by exact_mod_cast hm.2.1
      simpa [mul_comm] using h1
    obtain ⟨r, hrR, hlin⟩ := hRcov (a : ℤ) (b : ℤ) hdvdZ
    refine Finset.mem_biUnion.mpr ⟨r, hrR, ?_⟩
    have ha_le : (a : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hbox.1).2
    have hb_le : (b : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hbox.2).2
    refine mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le⟩,
      Finset.mem_Icc.mpr ⟨by omega, hb_le⟩⟩, hlin,
      by push_cast; linarith [hm.2.2.1], fun ℓ hℓ hd => hm.2.2.2 ℓ hℓ (Int.natCast_dvd_natCast.mp (by
        push_cast; simpa [mul_comm] using hd))⟩
  have hcard_img : S.card = (S.image fun ab : ℕ × ℕ => ((ab.1 : ℤ), (ab.2 : ℤ))).card :=
    (Finset.card_image_of_injective S fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)).symm
  have hle_sum : (S.card : ℝ) ≤ ∑ r ∈ Rset, ((siftedZ r).card : ℝ) := by
    have hnat : S.card ≤ ∑ r ∈ Rset, (siftedZ r).card := by
      rw [hcard_img]; exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hr_bd : ∀ r ∈ Rset, ((siftedZ r).card : ℝ) ≤
      (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
        50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1) :=
    fun r hr => selberg_lattice_upper_gen hc1 hc2 hm0_pos (hRsq r hr) hL hT hD
  have hSD_pos : 0 < SD := (selberg_diag_and_lam (fun ℓ hℓ => (hL ℓ hℓ).2.1) hD).1
  have hrhs_nn : 0 ≤ (Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
      50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1) := by positivity
  calc (S.card : ℝ) ≤ ∑ r ∈ Rset, ((siftedZ r).card : ℝ) := hle_sum
    _ ≤ ∑ _r ∈ Rset, ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
          50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := Finset.sum_le_sum hr_bd
    _ = (Rset.card : ℝ) * ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
          50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m₀.primeFactors.card * ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) / SD +
          50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) hrhs_nn

/- ### 4. Clean Exported Theorems for `R1.H2.R1.H2` -/

theorem mertens_lower_Icc (X : ℕ) (hX : 2 ≤ X) :
    Real.log (Real.log (X : ℝ)) - 2 ≤
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hset : Nat.primesBelow (X + 1) = (Finset.Icc 1 X).filter Nat.Prime := by
    ext p; simp only [Nat.mem_primesBelow, mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hlt, hp⟩ => ⟨⟨hp.pos, Nat.lt_succ_iff.mp hlt⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ => ⟨Nat.lt_succ_of_le hle, hp⟩⟩
  rw [← hset]
  exact mertens_lower X hX

theorem selberg_quad_upper_chernoff_gen {c₁ c₂ m₀ : ℕ} (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hm0_pos : 1 ≤ m₀) (hm0_sf : Squarefree m₀)
    (hm0_c1 : ∀ q ∈ m₀.primeFactors, ¬ q ∣ c₁)
    (hm0_J : ∀ q ∈ m₀.primeFactors, jacobiSym (-(c₁ * c₂ : ℤ)) q = 1)
    {L : Finset ℕ} {z₀ M D : ℕ} {T : ℝ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ jacobiSym (-(c₁ * c₂ : ℤ)) ℓ = 1 ∧ ℓ ≤ z₀)
    (hz₀ : 1 ≤ z₀) (hD : 1 ≤ D) (hzMD : z₀ ^ M ≤ D) (hT : 0 ≤ T)
    (hSD_lo : 0 < (∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
      ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))))) :
    let B := ⌊Real.sqrt T⌋₊
    let S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab =>
      m₀ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3 ∧
      (ab.1 : ℝ) ^ 2 * (c₁ : ℝ) ^ 3 + (ab.2 : ℝ) ^ 2 * (c₂ : ℝ) ^ 3 ≤ T ∧
      ∀ ℓ ∈ L, ¬ ℓ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3
    (S.card : ℝ) ≤ (2 : ℝ) ^ m₀.primeFactors.card *
      ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) /
        ((∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
          ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))))) +
        50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)) := by
  have hL6 : ∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ J((-(c₁ * c₂ : ℤ)) | ℓ) = 1 :=
    fun ℓ hℓ => ⟨(hL ℓ hℓ).1, (hL ℓ hℓ).2.1, (hL ℓ hℓ).2.2.1, (hL ℓ hℓ).2.2.2.1,
      (hL ℓ hℓ).2.2.2.2.1, (hL ℓ hℓ).2.2.2.2.2.1⟩
  have h1 := selberg_quad_upper_gen hc1 hc2 hm0_pos hm0_sf hm0_c1 hm0_J hL6 hT hD
  have h2 := selberg_SD_chernoff_lower (fun ℓ hℓ => ⟨(hL ℓ hℓ).1, (hL ℓ hℓ).2.1⟩) hz₀
    (fun ℓ hℓ => (hL ℓ hℓ).2.2.2.2.2.2) hzMD
  dsimp only at h1 h2 ⊢
  refine h1.trans ?_
  gcongr

end E1081Part2

theorem OMA.solution : OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2.H2 := by
  refine ⟨E1081Part2.mertens_lower_Icc, ?_⟩
  intro c₁ c₂ m₀ hc1 hc2 hm0_pos hm0_sf hm0_c1 hm0_J L z₀ M D T hL hz0 hD hzMD hT hSD
  exact E1081Part2.selberg_quad_upper_chernoff_gen hc1 hc2 hm0_pos hm0_sf hm0_c1 hm0_J hL hz0 hD hzMD hT hSD
