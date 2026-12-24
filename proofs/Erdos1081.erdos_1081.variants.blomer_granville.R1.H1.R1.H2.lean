import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1
import Mathlib

/-!
Elementary 2D Selberg sieve proof of the ordered overlap upper bound H2 in
OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1.
-/

namespace E1081Part1

open Finset BigOperators Real Chebyshev
open scoped NumberTheorySymbols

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

lemma inv_mul_log_le_log_log_diff {m : ℕ} (hm : 3 ≤ m) :
    (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
      Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1R : (2 : ℝ) ≤ (m - 1 : ℕ) := by
    have : 2 ≤ m - 1 := by omega
    exact_mod_cast this
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogm1_pos : 0 < Real.log ((m - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hdiff1 : (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (m - 1 : ℕ)) (by linarith : (0 : ℝ) < m))
    rw [Real.log_div (by linarith) (by linarith)] at h
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    have heq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -((1 : ℝ) / (m : ℝ)) := by
      rw [hcast]; field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring
    linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hlogm1_pos hlogm_pos)
  rw [Real.log_div hlogm1_pos.ne' hlogm_pos.ne'] at h2
  have h3 : (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) / Real.log (m : ℝ) ≤
      Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)) := by
    have heq : Real.log ((m - 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1 =
        -((Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) / Real.log (m : ℝ)) := by
      field_simp [hlogm_pos.ne']; ring
    linarith
  have h4 : (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
      (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) / Real.log (m : ℝ) := by
    rw [show (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) = ((1 : ℝ) / (m : ℝ)) / Real.log (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right hdiff1 hlogm_pos.le
  linarith

lemma sum_inv_mul_log_le (X : ℕ) (hX : 3 ≤ X) :
    ∑ m ∈ Icc 3 X, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤ Real.log (Real.log (X : ℝ)) + 1 := by
  have h1 : ∑ m ∈ Icc 3 X, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
      ∑ m ∈ Icc 3 X, (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ))) :=
    sum_le_sum fun m hm => inv_mul_log_le_log_log_diff (mem_Icc.mp hm).1
  have htel : ∑ m ∈ Icc 3 X, (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ))) =
      Real.log (Real.log (X : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    obtain ⟨k, rfl⟩ : ∃ k, X = k + 3 := ⟨X - 3, by omega⟩
    clear h1 hX
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, sum_Icc_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel] at h1
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hneg : -Real.log (Real.log 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < Real.log 2))
    rw [Real.log_inv] at h
    have : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      linarith
    linarith
  linarith

lemma theta_diff_eq (n : ℕ) (hn : 2 ≤ n) :
    θ (n : ℝ) - θ ((n - 1 : ℕ) : ℝ) = if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hsub : (Icc 0 (n - 1)).filter Nat.Prime ⊆ (Icc 0 n).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.sub_le n 1)⟩, hp.2⟩
  have hsdiff : (Icc 0 n).filter Nat.Prime \ (Icc 0 (n - 1)).filter Nat.Prime =
      if n.Prime then {n} else ∅ := by
    ext p
    split_ifs with hnp
    · simp only [mem_sdiff, mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, h1⟩, hp⟩, h2⟩
        by_contra hne
        exact h2 ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · rintro rfl
        exact ⟨⟨⟨Nat.zero_le _, le_rfl⟩, hnp⟩, fun h => by omega⟩
    · simp only [mem_sdiff, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
      rintro ⟨⟨_, h1⟩, hp⟩ h2
      have hne : p ≠ n := fun heq => hnp (heq ▸ hp)
      exact h2 ⟨Nat.zero_le _, by omega⟩ hp
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  split_ifs <;> simp

lemma mertens_upper (X : ℕ) (hX : 3 ≤ X) :
    ∑ p ∈ Nat.primesBelow (X + 1), (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) + 8 := by
  have hset : Nat.primesBelow (X + 1) = (Icc 2 X).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, mem_filter, mem_Icc]
    exact ⟨fun ⟨hlt, hp⟩ => ⟨⟨hp.two_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ => ⟨Nat.lt_succ_of_le hle, hp⟩⟩
  rw [hset]
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hrew : ∑ p ∈ (Icc 2 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Icc 2 X, (θ (n : ℝ) - θ ((n - 1 : ℕ) : ℝ)) * w n := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun n hn => ?_
    rw [theta_diff_eq n (mem_Icc.mp hn).1]
    split_ifs with hnp
    · have hlogne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hnp.one_lt)).ne'
      dsimp only [w]
      field_simp [hlogne]
    · simp
  rw [hrew]
  -- Summation by parts on Icc 2 X
  have hsbp : ∑ n ∈ Icc 2 X, (θ (n : ℝ) - θ ((n - 1 : ℕ) : ℝ)) * w n =
      θ (X : ℝ) * w X + ∑ n ∈ Icc 2 (X - 1), θ (n : ℝ) * (w n - w (n + 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, X = k + 2 := ⟨X - 2, by omega⟩
    clear hrew hset hX
    induction k with
    | zero =>
      have hθ1 : θ (1 : ℝ) = 0 := Chebyshev.theta_eq_zero_of_le_one (by norm_num)
      simp only [Nat.zero_add, Icc_self, sum_singleton, Nat.reduceSub, Nat.cast_one]
      have hemp : Icc 2 1 = ∅ := Icc_eq_empty (by omega)
      rw [hemp, sum_empty, add_zero, hθ1, sub_zero]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
      rw [show k + 2 + 1 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
      rw [show Icc 2 (k + 2) = insert (k + 2) (Icc 2 (k + 1)) by
        ext m; simp only [mem_Icc, mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
  rw [hsbp]
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hterm1 : θ (X : ℝ) * w X ≤ 3 := by
    have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have hθX : θ (X : ℝ) ≤ Real.log 4 * (X : ℝ) := Chebyshev.theta_le_log4_mul_x (by linarith)
    have hw_pos : 0 ≤ w X := by
      dsimp only [w]
      have : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
      positivity
    have h1 : θ (X : ℝ) * w X ≤ (Real.log 4 * (X : ℝ)) * w X :=
      mul_le_mul_of_nonneg_right hθX hw_pos
    have hlog2 : (1 : ℝ) / 2 < Real.log (X : ℝ) := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX2
      linarith
    have heq : (Real.log 4 * (X : ℝ)) * w X = Real.log 4 / Real.log (X : ℝ) := by
      dsimp only [w]
      field_simp [(by linarith : (X : ℝ) ≠ 0), (by linarith : Real.log (X : ℝ) ≠ 0)]
    rw [heq] at h1
    have : Real.log 4 / Real.log (X : ℝ) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log (X : ℝ))]
      linarith
    linarith
  have hterm2 : ∑ n ∈ Icc 2 (X - 1), θ (n : ℝ) * (w n - w (n + 1)) ≤
      (3 / 2) * (2 + Real.log (Real.log (X : ℝ)) + 1) := by
    have hmono : ∀ n ∈ Icc 2 (X - 1), 0 ≤ w n - w (n + 1) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      dsimp only [w]
      rw [sub_nonneg]
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hlogn1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by push_cast; linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      nlinarith
    have hstep1 : ∑ n ∈ Icc 2 (X - 1), θ (n : ℝ) * (w n - w (n + 1)) ≤
        ∑ n ∈ Icc 2 (X - 1), ((3 / 2 : ℝ) * (n : ℝ)) * (w n - w (n + 1)) := by
      refine sum_le_sum fun n hn => ?_
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hθn : θ (n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) :=
        (Chebyshev.theta_le_log4_mul_x hn0).trans (mul_le_mul_of_nonneg_right hlog4 hn0)
      exact mul_le_mul_of_nonneg_right hθn (hmono n hn)
    have hstep2 : ∑ n ∈ Icc 2 (X - 1), ((3 / 2 : ℝ) * (n : ℝ)) * (w n - w (n + 1)) =
        (3 / 2 : ℝ) * ∑ n ∈ Icc 2 (X - 1),
          ((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hln1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by push_cast; linarith)).ne'
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [w]
      field_simp [hln, hln1, hn0, hn10]
      push_cast
      ring
    rw [hstep2, sum_add_distrib] at hstep1
    have htel : ∑ n ∈ Icc 2 (X - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, X - 1 = k + 2 := ⟨X - 3, by omega⟩
      rw [hk]
      have heq : ∑ n ∈ Icc 2 (k + 2), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 / Real.log 2 - 1 / Real.log ((k + 3 : ℕ) : ℝ) := by
        clear hk
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
          rw [show k + 2 + 1 + 1 = k + 1 + 3 by omega, show k + 2 + 1 = k + 3 by omega]
          ring
      rw [heq]
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h1 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : 0 ≤ 1 / Real.log ((k + 3 : ℕ) : ℝ) := by
        have : 0 < Real.log ((k + 3 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 3))
        positivity
      linarith
    have hshift : ∑ n ∈ Icc 2 (X - 1), 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Icc 3 X, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; refine ⟨m - 1, ?_, by simp only [mem_Icc] at hm; omega⟩
        simp only [mem_Icc] at hm ⊢; omega
      · intro n _; rfl
    have hsum2 := sum_inv_mul_log_le X hX
    rw [hshift] at hstep1
    nlinarith
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := by
    have h3 : (Real.exp 1 : ℝ) ≤ (X : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (3 : ℝ) ≤ X := by exact_mod_cast hX
      linarith
    have h1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    exact Real.log_nonneg h1
  linarith

/- ### Section 2: Jacobi character partial sums and finite Dirichlet series bound -/

lemma jacobiSym_sum_range_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ a ∈ range p, J((a : ℤ) | p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Pick a non-square c in ZMod p
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    intro h2
    rw [ZMod.ringChar_zmod_n] at h2
    exact hp2 h2)
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
  set cNat : ℕ := c.val
  have hJc : J((cNat : ℤ) | p) = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    have : ((cNat : ℤ) : ZMod p) = c := by simp [cNat]
    rwa [this]
  have hcop : Nat.Coprime cNat p := by
    have hlt : cNat < p := c.val_lt
    have hpos : 0 < cNat := Nat.pos_of_ne_zero fun h => hc0 (by rw [← ZMod.natCast_zmod_val c]; simp [cNat, h])
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
  set S : ℤ := ∑ a ∈ range p, J((a : ℤ) | p)
  have hflip : -S = S := by
    calc -S = J((cNat : ℤ) | p) * S := by rw [hJc]; ring
      _ = ∑ a ∈ range p, J(((cNat * a : ℕ) : ℤ) | p) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [Nat.cast_mul, jacobiSym.mul_left]
      _ = ∑ a ∈ range p, J((((cNat * a) % p : ℕ) : ℤ) | p) := by
            refine sum_congr rfl fun a _ => ?_
            rw [jacobiSym.mod_left ((cNat * a : ℕ) : ℤ) p]
            rw [← Int.natCast_emod]
      _ = S := by
            refine Finset.sum_bij (fun a _ => (cNat * a) % p) ?_ ?_ ?_ ?_
            · intro a _; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
            · intro a₁ ha₁ a₂ ha₂ hEq
              have h1 : (c : ZMod p) * (a₁ : ZMod p) = (c : ZMod p) * (a₂ : ZMod p) := by
                have hz : (((cNat * a₁) % p : ℕ) : ZMod p) = (((cNat * a₂) % p : ℕ) : ZMod p) := by
                  rw [hEq]
                simp only [ZMod.natCast_mod, Nat.cast_mul, cNat, ZMod.natCast_zmod_val] at hz
                exact hz
              have h2 : (a₁ : ZMod p) = (a₂ : ZMod p) := mul_left_cancel₀ hc0 h1
              have h3 := congrArg ZMod.val h2
              rwa [ZMod.val_natCast_of_lt (mem_range.mp ha₁), ZMod.val_natCast_of_lt (mem_range.mp ha₂)] at h3
            · intro b hb
              set a : ZMod p := c⁻¹ * (b : ZMod p)
              refine ⟨a.val, mem_range.mpr a.val_lt, ?_⟩
              have h1 : (((cNat * a.val) % p : ℕ) : ZMod p) = (b : ZMod p) := by
                simp only [ZMod.natCast_mod, Nat.cast_mul, cNat, ZMod.natCast_zmod_val, a]
                rw [mul_inv_cancel_left₀ hc0]
              have h2 := congrArg ZMod.val h1
              rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
                ZMod.val_natCast_of_lt (mem_range.mp hb)] at h2
            · intro _ _; rfl
  omega

lemma jacobiSym_sum_range_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (_hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ a ∈ range (p * q), J((a : ℤ) | (p * q)) = 0 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have heq : ∑ a ∈ range (p * q), J((a : ℤ) | (p * q)) =
      (∑ x ∈ range p, J((x : ℤ) | p)) * (∑ y ∈ range q, J((y : ℤ) | q)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun a _ => (a % p, a % q)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a hp.pos), mem_range.mpr (Nat.mod_lt a hq.pos)⟩
    · intro a₁ ha₁ a₂ ha₂ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      have hm1 : a₁ ≡ a₂ [MOD p] := h1
      have hm2 : a₁ ≡ a₂ [MOD q] := h2
      have hm : a₁ ≡ a₂ [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha₁), Nat.mod_eq_of_lt (mem_range.mp ha₂)] at hm
    · intro ⟨x, y⟩ hxy
      rw [mem_product, mem_range, mem_range] at hxy
      let c := Nat.chineseRemainder hcop x y
      refine ⟨c.1 % (p * q), mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)), ?_⟩
      ext
      · dsimp only
        rw [Nat.mod_mul_right_mod, show c.1 % p = x % p from c.2.1, Nat.mod_eq_of_lt hxy.1]
      · dsimp only
        rw [Nat.mod_mul_left_mod, show c.1 % q = y % q from c.2.2, Nat.mod_eq_of_lt hxy.2]
    · intro a _
      rw [jacobiSym.mul_right' (a : ℤ) hp.ne_zero hq.ne_zero]
      congr 1
      · rw [jacobiSym.mod_left (a : ℤ) p, ← Int.natCast_emod]
      · rw [jacobiSym.mod_left (a : ℤ) q, ← Int.natCast_emod]
  rw [heq, jacobiSym_sum_range_prime hp hp2, zero_mul]

lemma jacobiSym_partial_sum_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (A B : ℕ) :
    |(∑ n ∈ Icc A B, (J((n : ℤ) | (p * q)) : ℝ))| ≤ ((p * q : ℕ) : ℝ) := by
  set Q := p * q
  have hQpos : 0 < Q := Nat.mul_pos hp.pos hq.pos
  have hzero : ∑ r ∈ range Q, (J((r : ℤ) | Q) : ℝ) = 0 := by
    exact_mod_cast jacobiSym_sum_range_mul_primes hp hq hp2 hq2 hpq
  have hblock : ∀ k : ℕ, ∑ r ∈ range Q, (J(((k + r : ℕ) : ℤ) | Q) : ℝ) = 0 := by
    intro k
    rw [← hzero]
    refine Finset.sum_bij (fun r _ => (k + r) % Q) ?_ ?_ ?_ ?_
    · intro r _; exact mem_range.mpr (Nat.mod_lt _ hQpos)
    · intro r₁ hr₁ r₂ hr₂ hEq
      have h1 : (k + r₁ : ZMod Q) = (k + r₂ : ZMod Q) := by
        have := congrArg (fun n : ℕ => (n : ZMod Q)) hEq
        simpa [ZMod.natCast_mod] using this
      have h2 : (r₁ : ZMod Q) = (r₂ : ZMod Q) := add_left_cancel h1
      have h3 := congrArg ZMod.val h2
      have : NeZero Q := ⟨hQpos.ne'⟩
      rwa [ZMod.val_natCast_of_lt (mem_range.mp hr₁), ZMod.val_natCast_of_lt (mem_range.mp hr₂)] at h3
    · intro b hb
      let r := (b + Q - k % Q) % Q
      refine ⟨r, mem_range.mpr (Nat.mod_lt _ hQpos), ?_⟩
      have h1 : ((k + r : ℕ) : ZMod Q) = (b : ZMod Q) := by
        have hklt : k % Q < Q := Nat.mod_lt k hQpos
        have : NeZero Q := ⟨hQpos.ne'⟩
        simp only [Nat.cast_add, r, ZMod.natCast_mod]
        have hsub : ((b + Q - k % Q : ℕ) : ZMod Q) = (b : ZMod Q) + (Q : ZMod Q) - ((k % Q : ℕ) : ZMod Q) := by
          rw [Nat.cast_sub (by omega : k % Q ≤ b + Q), Nat.cast_add]
        rw [hsub, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
        ring
      have : NeZero Q := ⟨hQpos.ne'⟩
      have h2 := congrArg ZMod.val h1
      rw [← ZMod.natCast_mod (k + r) Q] at h2
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hQpos), ZMod.val_natCast_of_lt (mem_range.mp hb)] at h2
    · intro r _
      congr 1
      rw [jacobiSym.mod_left ((k + r : ℕ) : ℤ) Q, ← Int.natCast_emod]
  -- Reduce Icc A B modulo blocks of length Q by strong induction on (B + 1 - A)
  have hmain : ∀ L A : ℕ, |∑ i ∈ range L, (J(((A + i : ℕ) : ℤ) | Q) : ℝ)| ≤ (Q : ℝ) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro A
      by_cases hLQ : L < Q
      · calc |∑ i ∈ range L, (J(((A + i : ℕ) : ℤ) | Q) : ℝ)|
            ≤ ∑ i ∈ range L, |(J(((A + i : ℕ) : ℤ) | Q) : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ range L, (1 : ℝ) := by
              refine sum_le_sum fun i _ => ?_
              have hle : |J(((A + i : ℕ) : ℤ) | Q)| ≤ 1 := by
                rcases eq_or_ne (J(((A + i : ℕ) : ℤ) | Q)) 0 with h0 | hne
                · rw [h0]; norm_num
                · have hcop : (((A + i : ℕ) : ℤ).gcd Q) = 1 := by
                    by_contra hc
                    exact hne ((@jacobiSym.eq_zero_iff_not_coprime _ _ ⟨hQpos.ne'⟩).mpr hc)
                  rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> rw [h1] <;> norm_num
              exact_mod_cast hle
          _ = (L : ℝ) := by simp
          _ ≤ (Q : ℝ) := by exact_mod_cast hLQ.le
      · push Not at hLQ
        have hsplit : ∑ i ∈ range L, (J(((A + i : ℕ) : ℤ) | Q) : ℝ) =
            (∑ i ∈ range Q, (J(((A + i : ℕ) : ℤ) | Q) : ℝ)) +
            (∑ i ∈ range (L - Q), (J((((A + Q) + i : ℕ) : ℤ) | Q) : ℝ)) := by
          conv_lhs => rw [show L = Q + (L - Q) by omega, Finset.sum_range_add]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [show A + (Q + i) = A + Q + i by omega]
        rw [hsplit, hblock A, zero_add]
        exact ih (L - Q) (by omega) (A + Q)
  by_cases hAB : A ≤ B
  · have hrew : ∑ n ∈ Icc A B, (J((n : ℤ) | Q) : ℝ) =
        ∑ i ∈ range (B + 1 - A), (J(((A + i : ℕ) : ℤ) | Q) : ℝ) := by
      refine Finset.sum_bij (fun n _ => n - A) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
      · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
      · intro i hi; refine ⟨A + i, ?_, by omega⟩
        simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro n hn; simp only [mem_Icc] at hn; congr 2; omega
    rw [hrew]
    exact hmain (B + 1 - A) A
  · rw [Finset.Icc_eq_empty (by omega), sum_empty, abs_zero]
    positivity

lemma abel_jacobi_sum_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) {σ : ℝ} (hσ : 1 ≤ σ) (M : ℕ) :
    ∑ b ∈ Icc 1 M, (J((b : ℤ) | (p * q)) : ℝ) * (b : ℝ) ^ (-σ) ≤
      2 + Real.log ((p * q : ℕ) : ℝ) := by
  set Q := p * q
  have hQpos : 1 ≤ Q := Nat.mul_pos hp.pos hq.pos
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQpos)
  have hterm_le : ∀ b ∈ Icc 1 M, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) ≤ (1 : ℝ) / (b : ℝ) := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
    have hJ : (J((b : ℤ) | Q) : ℝ) ≤ 1 := by
      have : NeZero Q := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
      rcases eq_or_ne (J((b : ℤ) | Q)) 0 with h0 | hne
      · simp [h0]
      · have hcop : ((b : ℤ).gcd Q) = 1 := by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> norm_num [h1]
    have hpow : (b : ℝ) ^ (-σ) ≤ (b : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    rw [Real.rpow_neg_one, ← one_div] at hpow
    have hnn : 0 ≤ (b : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    calc (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ)
        ≤ 1 * (b : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right hJ hnn
      _ = (b : ℝ) ^ (-σ) := one_mul _
      _ ≤ (1 : ℝ) / (b : ℝ) := hpow
  by_cases hMQ : M ≤ Q
  · rcases eq_or_ne M 0 with rfl | hM0
    · simp; linarith
    · calc ∑ b ∈ Icc 1 M, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ)
          ≤ ∑ b ∈ Icc 1 M, (1 : ℝ) / (b : ℝ) := sum_le_sum hterm_le
        _ ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M (Nat.pos_of_ne_zero hM0)
        _ ≤ 1 + Real.log (Q : ℝ) := by
            linarith [Real.log_le_log (by positivity : (0 : ℝ) < M) (by exact_mod_cast hMQ : (M : ℝ) ≤ Q)]
        _ ≤ 2 + Real.log (Q : ℝ) := by linarith
  · push Not at hMQ
    have hsplit : ∑ b ∈ Icc 1 M, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) =
        (∑ b ∈ Icc 1 Q, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ)) +
        (∑ b ∈ Icc (Q + 1) M, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ)) := by
      have hdisj : Disjoint (Icc 1 Q) (Icc (Q + 1) M) := by
        rw [Finset.disjoint_left]; intro b h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hunion : Icc 1 Q ∪ Icc (Q + 1) M = Icc 1 M := by
        ext b; simp only [mem_union, mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have hfirst : ∑ b ∈ Icc 1 Q, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) ≤ 1 + Real.log (Q : ℝ) := by
      calc ∑ b ∈ Icc 1 Q, (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ)
          ≤ ∑ b ∈ Icc 1 Q, (1 : ℝ) / (b : ℝ) := sum_le_sum fun b hb =>
              hterm_le b (mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans hMQ.le⟩)
        _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q hQpos
    -- Summation by parts on Icc (Q + 1) M
    let S : ℕ → ℝ := fun k => ∑ j ∈ Icc (Q + 1) k, (J((j : ℤ) | Q) : ℝ)
    let w : ℕ → ℝ := fun b => (b : ℝ) ^ (-σ)
    have hS_bound : ∀ k, S k ≤ (Q : ℝ) := fun k =>
      (le_abs_self _).trans (jacobiSym_partial_sum_bound hp hq hp2 hq2 hpq (Q + 1) k)
    have hsbp : ∑ b ∈ Icc (Q + 1) M, (J((b : ℤ) | Q) : ℝ) * w b =
        S M * w M + ∑ b ∈ Icc (Q + 1) (M - 1), S b * (w b - w (b + 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, M = Q + 1 + k := ⟨M - (Q + 1), by omega⟩
      clear hfirst hsplit hMQ hterm_le hS_bound
      induction k with
      | zero =>
        simp only [Nat.add_zero, Icc_self, sum_singleton]
        have hsub1 : Q + 1 - 1 = Q := by omega
        rw [hsub1, Icc_eq_empty (by omega : ¬ Q + 1 ≤ Q), sum_empty, add_zero]
        simp [S]
      | succ k ih =>
        rw [show Q + 1 + (k + 1) = (Q + 1 + k) + 1 by omega, sum_Icc_succ_top (by omega), ih]
        rw [show Q + 1 + k + 1 - 1 = Q + 1 + k by omega]
        have hSk : S (Q + 1 + k + 1) = S (Q + 1 + k) + (J(((Q + 1 + k + 1 : ℕ) : ℤ) | Q) : ℝ) := by
          dsimp only [S]
          rw [sum_Icc_succ_top (by omega)]
        rw [hSk]
        have hins : Icc (Q + 1) (Q + 1 + k) =
            insert (Q + 1 + k) (Icc (Q + 1) (Q + 1 + k - 1)) := by
          ext b; simp only [mem_Icc, mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        ring
    have htail : ∑ b ∈ Icc (Q + 1) M, (J((b : ℤ) | Q) : ℝ) * w b ≤ 1 := by
      rw [hsbp]
      have hw_nonneg : 0 ≤ w M := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hw_dec : ∀ b ∈ Icc (Q + 1) (M - 1), 0 ≤ w b - w (b + 1) := by
        intro b hb
        dsimp only [w]
        rw [sub_nonneg]
        have hbpos : (0 : ℝ) < b := by
          have : 1 ≤ b := by have := (mem_Icc.mp hb).1; omega
          exact_mod_cast this
        rw [Real.rpow_neg hbpos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbpos _)
          (Real.rpow_le_rpow hbpos.le (by push_cast; linarith) (by linarith))
      have h1 : S M * w M + ∑ b ∈ Icc (Q + 1) (M - 1), S b * (w b - w (b + 1)) ≤
          (Q : ℝ) * w M + ∑ b ∈ Icc (Q + 1) (M - 1), (Q : ℝ) * (w b - w (b + 1)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hS_bound M) hw_nonneg) ?_
        exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hS_bound b) (hw_dec b hb)
      have htel : (Q : ℝ) * w M + ∑ b ∈ Icc (Q + 1) (M - 1), (Q : ℝ) * (w b - w (b + 1)) =
          (Q : ℝ) * w (Q + 1) := by
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        obtain ⟨k, rfl⟩ : ∃ k, M = Q + 1 + k := ⟨M - (Q + 1), by omega⟩
        clear h1 hw_dec hw_nonneg hsbp hfirst hsplit hMQ hterm_le hS_bound
        induction k with
        | zero =>
          simp only [Nat.add_zero]
          have hsub1 : Q + 1 - 1 = Q := by omega
          rw [hsub1, Icc_eq_empty (by omega : ¬ Q + 1 ≤ Q), sum_empty, add_zero]
        | succ k ih =>
          rw [show Q + 1 + (k + 1) = (Q + 1 + k) + 1 by omega]
          rw [show Q + 1 + k + 1 - 1 = Q + 1 + k by omega]
          have hins : Icc (Q + 1) (Q + 1 + k) =
              insert (Q + 1 + k) (Icc (Q + 1) (Q + 1 + k - 1)) := by
            ext b; simp only [mem_Icc, mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp)]
          linarith
      rw [htel] at h1
      have hwQ : (Q : ℝ) * w (Q + 1) ≤ 1 := by
        dsimp only [w]
        have hQ1 : (1 : ℝ) ≤ (Q + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ Q + 1)
        have hpow : ((Q + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((Q + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q)
        have hfrac : (Q : ℝ) * ((Q + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact_mod_cast Nat.le_succ Q
        linarith
      linarith
    linarith

lemma rpow_sum_le_one_add_inv {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∑ a ∈ Icc 1 N, (a : ℝ) ^ (-(1 + η)) ≤ 1 + 1 / η := by
  have hstep : ∀ a ∈ Icc 2 N, (a : ℝ) ^ (-(1 + η)) ≤
      (1 / η) * (((a - 1 : ℕ) : ℝ) ^ (-η) - (a : ℝ) ^ (-η)) := by
    intro a ha
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp ha).1
    have ha1pos : (0 : ℝ) < (a - 1 : ℕ) := by
      have : 1 ≤ a - 1 := by have := (mem_Icc.mp ha).1; omega
      exact_mod_cast this
    have ha1eq : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := (mem_Icc.mp ha).1; omega : 1 ≤ a)]; norm_num
    have hlog : (1 : ℝ) / (a : ℝ) ≤ Real.log ((a : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha1pos (by linarith : (0 : ℝ) < a))
      rw [Real.log_div ha1pos.ne' (by linarith)] at h
      rw [Real.log_div (by linarith) ha1pos.ne']
      have heq : ((a - 1 : ℕ) : ℝ) / (a : ℝ) - 1 = -(1 / (a : ℝ)) := by
        rw [ha1eq]; field_simp [(by linarith : (a : ℝ) ≠ 0)]; ring
      linarith
    have hexp : 1 + η / (a : ℝ) ≤ ((a : ℝ) / ((a - 1 : ℕ) : ℝ)) ^ η := by
      rw [Real.rpow_def_of_pos (div_pos (by linarith) ha1pos)]
      have h1 : η / (a : ℝ) ≤ Real.log ((a : ℝ) / ((a - 1 : ℕ) : ℝ)) * η := by
        rw [div_eq_mul_inv, mul_comm (Real.log _)]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hlog) hη.le
      linarith [Real.add_one_le_exp (Real.log ((a : ℝ) / ((a - 1 : ℕ) : ℝ)) * η)]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ a) (-η))
    have hLHS : (1 + η / (a : ℝ)) * (a : ℝ) ^ (-η) = (a : ℝ) ^ (-η) + η * (a : ℝ) ^ (-(1 + η)) := by
      have hpow : (a : ℝ) ^ (-(1 + η)) = (a : ℝ)⁻¹ * (a : ℝ) ^ (-η) := by
        rw [show -(1 + η) = (-1 : ℝ) + (-η) by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
      rw [hpow, div_eq_mul_inv]
      ring
    have hRHS : ((a : ℝ) / ((a - 1 : ℕ) : ℝ)) ^ η * (a : ℝ) ^ (-η) = ((a - 1 : ℕ) : ℝ) ^ (-η) := by
      rw [Real.div_rpow (by linarith) ha1pos.le, div_mul_eq_mul_div,
        ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, one_div,
        Real.rpow_neg ha1pos.le]
    rw [hLHS, hRHS] at hmul
    rw [one_div_mul_eq_div, le_div_iff₀ hη]
    linarith
  cases N with
  | zero => simp; positivity
  | succ M =>
    cases M with
    | zero => simp; positivity
    | succ K =>
      have hsplit : ∑ a ∈ Icc 1 (K + 2), (a : ℝ) ^ (-(1 + η)) =
          1 + ∑ a ∈ Icc 2 (K + 2), (a : ℝ) ^ (-(1 + η)) := by
        have hdisj : Disjoint ({1} : Finset ℕ) (Icc 2 (K + 2)) := by
          rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_singleton, mem_Icc] at h1 h2; omega
        have hunion : ({1} : Finset ℕ) ∪ Icc 2 (K + 2) = Icc 1 (K + 2) := by
          ext a; simp only [mem_union, mem_singleton, mem_Icc]; omega
        rw [← hunion, Finset.sum_union hdisj, sum_singleton]
        simp
      rw [hsplit]
      have hsum := sum_le_sum hstep
      have htel : ∑ a ∈ Icc 2 (K + 2),
          (1 / η) * (((a - 1 : ℕ) : ℝ) ^ (-η) - (a : ℝ) ^ (-η)) =
          (1 / η) * (1 - ((K + 2 : ℕ) : ℝ) ^ (-η)) := by
        rw [← Finset.mul_sum]
        congr 1
        clear hstep hsplit hsum
        induction K with
        | zero => simp
        | succ k ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [htel] at hsum
      have hnn : (0 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ (-η) := Real.rpow_nonneg (by positivity) _
      have hbound : (1 / η) * (1 - ((K + 2 : ℕ) : ℝ) ^ (-η)) ≤ 1 / η := by
        have : 1 - ((K + 2 : ℕ) : ℝ) ^ (-η) ≤ 1 := by linarith
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hη]
      linarith

/-- Multiplicativity of `∑_{d ∣ n} J(d | Q)` for coprime factors. -/
lemma sum_divisors_jacobiSym_mul (Q : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, J((d : ℤ) | Q) =
      (∑ x ∈ a.divisors, J((x : ℤ) | Q)) * (∑ y ∈ b.divisors, J((y : ℤ) | Q)) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero ha hb⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
    dsimp only at hEq
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
    have hy1_cop : a.Coprime y₁ := hcop.coprime_dvd_right h₁.2.1
    have hy2_cop : a.Coprime y₂ := hcop.coprime_dvd_right h₂.2.1
    have hx_eq : x₁ = x₂ := by
      have g1 : (x₁ * y₁).gcd a = x₁ := by
        rw [hy1_cop.symm.gcd_mul_right_cancel x₁, Nat.gcd_eq_left h₁.1.1]
      have g2 : (x₂ * y₂).gcd a = x₂ := by
        rw [hy2_cop.symm.gcd_mul_right_cancel x₂, Nat.gcd_eq_left h₂.1.1]
      rw [← g1, hEq, g2]
    subst hx_eq
    have hx_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero ha)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hx_pos hEq)
  · intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact ⟨(x, y), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, rfl⟩
  · intro ⟨x, y⟩ _; dsimp only; rw [Nat.cast_mul, jacobiSym.mul_left]

/-- Divisor sum of a Jacobi character `f_Q(n) = ∑_{d ∣ n} J(d | Q)` is always nonnegative. -/
lemma sum_divisors_jacobiSym_nonneg (Q : ℕ) :
    ∀ n : ℕ, 0 ≤ ∑ d ∈ n.divisors, J((d : ℤ) | Q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    set k := n.factorization p
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 hpn
    set m := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hmul, h, mul_zero])
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpk1 : p ^ (k + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hpk1
      omega
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      calc m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
        _ = n := hmul
    have hsplit : ∑ d ∈ n.divisors, J((d : ℤ) | Q) =
        (∑ a ∈ (p ^ k).divisors, J((a : ℤ) | Q)) * (∑ b ∈ m.divisors, J((b : ℤ) | Q)) := by
      rw [← hmul]
      exact sum_divisors_jacobiSym_mul Q (pow_pos hp.pos k).ne' hm_pos.ne' hcop
    rw [hsplit]
    have hpp_nn : 0 ≤ ∑ a ∈ (p ^ k).divisors, J((a : ℤ) | Q) := by
      rw [Nat.divisors_prime_pow hp]
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hgeom : ∀ j : ℕ, J(((p ^ j : ℕ) : ℤ) | Q) = (J((p : ℤ) | Q)) ^ j := by
        intro j; rw [Nat.cast_pow, jacobiSym.pow_left]
      simp_rw [hgeom]
      have hvals : J((p : ℤ) | Q) = 0 ∨ J((p : ℤ) | Q) = 1 ∨ J((p : ℤ) | Q) = -1 := by
        rcases eq_or_ne Q 0 with rfl | hQ0
        · simp [jacobiSym]
        · have : NeZero Q := ⟨hQ0⟩
          rcases eq_or_ne (J((p : ℤ) | Q)) 0 with h0 | hne
          · exact Or.inl h0
          · have hcop' : ((p : ℤ).gcd Q) = 1 := by
              by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
            exact Or.inr (jacobiSym.eq_one_or_neg_one hcop')
      rcases hvals with h0 | h1 | hm1
      · rw [h0]
        refine Finset.sum_nonneg fun i _ => ?_
        cases i <;> simp
      · rw [h1]; simp; positivity
      · rw [hm1]
        clear hsplit hmul hcop hm_lt hpk_dvd hpn hk_pos hp
        induction k with
        | zero => simp
        | succ t iht =>
          rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [show r + r + 1 + 1 = (r + r + 1) + 1 by omega, Finset.sum_range_succ]
            have hsum_even : ∑ i ∈ range (r + r + 1), (-1 : ℤ) ^ i = 1 := by
              clear iht
              induction r with
              | zero => simp
              | succ s ihs =>
                rw [show s + 1 + (s + 1) + 1 = (s + s + 1) + 2 by omega,
                  Finset.sum_range_succ, Finset.sum_range_succ, ihs]
                have h1 : (-1 : ℤ) ^ (s + s + 1) = -1 := by
                  rw [show s + s + 1 = 2 * s + 1 by omega, pow_succ, pow_mul]; norm_num
                have h2 : (-1 : ℤ) ^ (s + s + 1 + 1) = 1 := by
                  rw [show s + s + 1 + 1 = 2 * (s + 1) by omega, pow_mul]; norm_num
                linarith
            have hlast : (-1 : ℤ) ^ (r + r + 1) = -1 := by
              rw [show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
            linarith
          · rw [show 2 * r + 1 + 1 + 1 = (2 * r + 1 + 1) + 1 by omega, Finset.sum_range_succ]
            have hlast : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := by
              rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            linarith
    exact mul_nonneg hpp_nn (ih m hm_lt)

lemma sum_divisors_jacobiSym_prod_primes (Q : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ d ∈ (∏ p ∈ T, p).divisors, J((d : ℤ) | Q) = ∏ p ∈ T, (1 + J((p : ℤ) | Q)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hT p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      sum_divisors_jacobiSym_mul Q hp.ne_zero hs_pos.ne' hcop,
      ih hs, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    simp

lemma sum_one_add_jacobi_div_rpow_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) {η : ℝ} (hη : 0 < η) (z0 : ℕ) :
    ∑ l ∈ Nat.primesBelow (z0 + 1),
        (1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η)) ≤
      Real.log ((1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ))) + 4 := by
  set Q := p * q
  set σ := 1 + η
  set P := Nat.primesBelow (z0 + 1)
  set N := ∏ l ∈ P, l
  have hN_pos : 1 ≤ N := Finset.one_le_prod' fun l hl => (Nat.mem_primesBelow.mp hl).2.pos
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hp.pos hq.pos
  -- Step 1: Euler product expansion over squarefree subsets of P
  have hprod_eq : ∏ l ∈ P, (1 + (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) =
      ∑ T ∈ P.powerset, ((∑ d ∈ (∏ l ∈ T, l).divisors, J((d : ℤ) | Q) : ℤ) : ℝ) *
        ((∏ l ∈ T, l : ℕ) : ℝ) ^ (-σ) := by
    rw [Finset.prod_one_add]
    refine sum_congr rfl fun T hT => ?_
    have hT_prime : ∀ l ∈ T, l.Prime := fun l hl => (Nat.mem_primesBelow.mp (mem_powerset.mp hT hl)).2
    rw [Finset.prod_mul_distrib]
    congr 1
    · exact_mod_cast (sum_divisors_jacobiSym_prod_primes Q T hT_prime).symm
    · rw [Nat.cast_prod, Real.finsetProd_rpow T (fun l : ℕ => (l : ℝ)) (fun l _ => Nat.cast_nonneg l)]
  -- Step 2: Injectivity of T ↦ ∏ l ∈ T, l into Icc 1 N
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ l ∈ T, l) ↑P.powerset := by
    intro T₁ h₁ T₂ h₂ hEq
    dsimp only at hEq
    have h1 : ∀ l ∈ T₁, l.Prime := fun l hl => (Nat.mem_primesBelow.mp (mem_powerset.mp h₁ hl)).2
    have h2 : ∀ l ∈ T₂, l.Prime := fun l hl => (Nat.mem_primesBelow.mp (mem_powerset.mp h₂ hl)).2
    ext l
    by_cases hl : l.Prime
    · constructor <;> intro hm
      · have hd : l ∣ ∏ m ∈ T₂, m := by rw [← hEq]; exact Finset.dvd_prod_of_mem _ hm
        obtain ⟨m, hm2, hlm⟩ := (hl.prime.dvd_finsetProd_iff _).mp hd
        rwa [(Nat.prime_dvd_prime_iff_eq hl (h2 m hm2)).mp hlm]
      · have hd : l ∣ ∏ m ∈ T₁, m := by rw [hEq]; exact Finset.dvd_prod_of_mem _ hm
        obtain ⟨m, hm1, hlm⟩ := (hl.prime.dvd_finsetProd_iff _).mp hd
        rwa [(Nat.prime_dvd_prime_iff_eq hl (h1 m hm1)).mp hlm]
    · constructor <;> intro hm
      · exact absurd (h1 l hm) hl
      · exact absurd (h2 l hm) hl
  have hprod_le_N : ∏ l ∈ P, (1 + (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) ≤
      ∑ n ∈ Icc 1 N, ((∑ d ∈ n.divisors, J((d : ℤ) | Q) : ℤ) : ℝ) * (n : ℝ) ^ (-σ) := by
    rw [hprod_eq]
    rw [← Finset.sum_image (f := fun n : ℕ => ((∑ d ∈ n.divisors, J((d : ℤ) | Q) : ℤ) : ℝ) * (n : ℝ) ^ (-σ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
      have hsub := mem_powerset.mp hT
      have hpos : 1 ≤ ∏ l ∈ T, l := Finset.one_le_prod' fun l hl =>
        (Nat.mem_primesBelow.mp (hsub hl)).2.pos
      have hdvd : (∏ l ∈ T, l) ∣ N := by
        dsimp only [N]; rw [← Finset.prod_sdiff hsub]; exact dvd_mul_left _ _
      exact mem_Icc.mpr ⟨hpos, Nat.le_of_dvd hN_pos hdvd⟩
    · intro n _ _
      exact mul_nonneg (by exact_mod_cast sum_divisors_jacobiSym_nonneg Q n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- Step 3: Dirichlet hyperbola identity ∑_{n ≤ N} f(n) n^{-σ} = ∑_{a ≤ N} a^{-σ} ∑_{b ≤ N/a} χ(b) b^{-σ}
  have hdir : ∑ n ∈ Icc 1 N, ((∑ d ∈ n.divisors, J((d : ℤ) | Q) : ℤ) : ℝ) * (n : ℝ) ^ (-σ) =
      ∑ a ∈ Icc 1 N, (a : ℝ) ^ (-σ) * ∑ b ∈ Icc 1 (N / a), (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) := by
    have hL : ∑ n ∈ Icc 1 N, ((∑ d ∈ n.divisors, J((d : ℤ) | Q) : ℤ) : ℝ) * (n : ℝ) ^ (-σ) =
        ∑ p ∈ (Icc 1 N).sigma (fun n => n.divisors), (J((p.2 : ℤ) | Q) : ℝ) * (p.1 : ℝ) ^ (-σ) := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
    have hR : ∑ a ∈ Icc 1 N, (a : ℝ) ^ (-σ) * ∑ b ∈ Icc 1 (N / a), (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) =
        ∑ p ∈ (Icc 1 N).sigma (fun a => Icc 1 (N / a)),
          ((p.1 : ℝ) ^ (-σ) * ((J((p.2 : ℤ) | Q) : ℝ) * (p.2 : ℝ) ^ (-σ))) := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hL, hR]
    symm
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [mem_sigma, mem_Icc, mem_Icc] at hab
      rw [mem_sigma, mem_Icc, Nat.mem_divisors]
      refine ⟨⟨Nat.mul_pos hab.1.1 hab.2.1, ?_⟩, dvd_mul_left b a, (Nat.mul_pos hab.1.1 hab.2.1).ne'⟩
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hab.2.2
        _ ≤ N := Nat.mul_div_le N a
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      have hb : b₁ = b₂ := by simpa using congrArg Sigma.snd hEq
      subst hb
      have hmul : a₁ * b₁ = a₂ * b₁ := by simpa using congrArg Sigma.fst hEq
      rw [mem_sigma, mem_Icc, mem_Icc] at h₁
      have ha : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right h₁.2.1 hmul
      subst ha; rfl
    · intro ⟨n, b⟩ hnb
      rw [mem_sigma, mem_Icc, Nat.mem_divisors] at hnb
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hnb.2.1 hnb.1.1
      set a := n / b
      have hab : a * b = n := Nat.div_mul_cancel hnb.2.1
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hab
        have : 1 ≤ n := hnb.1.1
        omega
      have ha_le : a ≤ N := (Nat.div_le_self n b).trans hnb.1.2
      have hb_le : b ≤ N / a := by
        rw [Nat.le_div_iff_mul_le ha_pos]
        rw [mul_comm, hab]
        exact hnb.1.2
      refine ⟨⟨a, b⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, ?_⟩
      simp [hab]
    · intro ⟨a, b⟩ hab
      dsimp only
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      ring
  have hupper : ∑ n ∈ Icc 1 N, ((∑ d ∈ n.divisors, J((d : ℤ) | Q) : ℤ) : ℝ) * (n : ℝ) ^ (-σ) ≤
      (1 + 1 / η) * (2 + Real.log (Q : ℝ)) := by
    rw [hdir]
    have h1 : ∑ a ∈ Icc 1 N, (a : ℝ) ^ (-σ) * ∑ b ∈ Icc 1 (N / a), (J((b : ℤ) | Q) : ℝ) * (b : ℝ) ^ (-σ) ≤
        ∑ a ∈ Icc 1 N, (a : ℝ) ^ (-σ) * (2 + Real.log (Q : ℝ)) := by
      refine sum_le_sum fun a _ => ?_
      exact mul_le_mul_of_nonneg_left (abel_jacobi_sum_le hp hq hp2 hq2 hpq (by linarith) (N / a))
        (Real.rpow_nonneg (Nat.cast_nonneg a) _)
    rw [← Finset.sum_mul] at h1
    have hlog_pos : 0 ≤ 2 + Real.log (Q : ℝ) := by
      have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ_pos)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (rpow_sum_le_one_add_inv hη N) hlog_pos)
  -- Step 4: Take log and apply u - u^2 ≤ log(1 + u)
  have hu_nn : ∀ l ∈ P, 0 ≤ (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ) := by
    intro l _
    have hJ : -1 ≤ (J((l : ℤ) | Q) : ℝ) := by
      have : NeZero Q := ⟨by omega⟩
      rcases eq_or_ne (J((l : ℤ) | Q)) 0 with h0 | hne
      · simp [h0]
      · have hcop : ((l : ℤ).gcd Q) = 1 := by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> norm_num [h1]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg l) _)
  have hprod_pos : 0 < ∏ l ∈ P, (1 + (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) :=
    Finset.prod_pos fun l hl => by linarith [hu_nn l hl]
  have hlog_le : Real.log (∏ l ∈ P, (1 + (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ))) ≤
      Real.log ((1 + 1 / η) * (2 + Real.log (Q : ℝ))) :=
    Real.log_le_log hprod_pos (hprod_le_N.trans hupper)
  rw [Real.log_prod fun l hl => by linarith [hu_nn l hl]] at hlog_le
  have hsum_low : ∑ l ∈ P, ((1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ) -
        ((1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) ^ 2) ≤
      ∑ l ∈ P, Real.log (1 + (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) :=
    sum_le_sum fun l hl => sub_sq_le_log_one_add (hu_nn l hl)
  rw [sum_sub_distrib] at hsum_low
  have hsq_le : ∑ l ∈ P, ((1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) ^ 2 ≤ 4 := by
    calc ∑ l ∈ P, ((1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) ^ 2
        ≤ ∑ l ∈ P, 4 * ((1 : ℝ) / ((l : ℝ) ^ 2)) := by
            refine sum_le_sum fun l hl => ?_
            have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.mem_primesBelow.mp hl).2.two_le
            have hJ : (J((l : ℤ) | Q) : ℝ) ≤ 1 := by
              have : NeZero Q := ⟨by omega⟩
              rcases eq_or_ne (J((l : ℤ) | Q)) 0 with h0 | hne
              · simp [h0]
              · have hcop : ((l : ℤ).gcd Q) = 1 := by
                  by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
                rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> norm_num [h1]
            have hpow : (l : ℝ) ^ (-σ) ≤ (1 : ℝ) / (l : ℝ) := by
              have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ l) (by linarith : -σ ≤ -1)
              rwa [Real.rpow_neg_one, ← one_div] at h1
            have hu_le : (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ) ≤ 2 * ((1 : ℝ) / (l : ℝ)) := by
              have hnn : 0 ≤ (l : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
              calc (1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)
                  ≤ 2 * (l : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right (by linarith) hnn
                _ ≤ 2 * ((1 : ℝ) / (l : ℝ)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
            have hsq := sq_le_sq' (by linarith [hu_nn l hl]) hu_le
            calc ((1 + (J((l : ℤ) | Q) : ℝ)) * (l : ℝ) ^ (-σ)) ^ 2
                ≤ (2 * ((1 : ℝ) / (l : ℝ))) ^ 2 := hsq
              _ = 4 * ((1 : ℝ) / ((l : ℝ) ^ 2)) := by ring
      _ = 4 * ∑ l ∈ P, (1 : ℝ) / ((l : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ n ∈ Icc 2 z0, (1 : ℝ) / ((n : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro l hl
            have ⟨hlt, hlp⟩ := Nat.mem_primesBelow.mp hl
            exact mem_Icc.mpr ⟨hlp.two_le, Nat.lt_succ_iff.mp hlt⟩
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (inv_sq_sum_le_one z0) (by norm_num)
      _ = 4 := mul_one 4
  linarith

/-- Quadratic reciprocity relation: for primes `p, q ≡ 3 (mod 4)` and odd prime `l` coprime to `p*q`,
`J(-p | l) * J(-q | l) = J(l | p * q)`. -/
lemma jacobiSym_neg_mul_eq {p q l : ℕ} (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hl_odd : Odd l) :
    J((-(p : ℤ)) | l) * J((-(q : ℤ)) | l) = J((l : ℤ) | (p * q)) := by
  have hpq4 : (p * q) % 4 = 1 := by
    rw [Nat.mul_mod, hp4, hq4]
  calc J((-(p : ℤ)) | l) * J((-(q : ℤ)) | l)
      = J((-(p : ℤ)) * (-(q : ℤ)) | l) := (jacobiSym.mul_left _ _ _).symm
    _ = J(((p * q : ℕ) : ℤ) | l) := by push_cast; ring_nf
    _ = J((l : ℤ) | (p * q)) := jacobiSym.quadratic_reciprocity_one_mod_four hpq4 hl_odd

end E1081Part1

namespace E1081Part2

open Finset BigOperators Real
open scoped NumberTheorySymbols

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
def badPairs (p d : ℕ) : Finset (ℕ × ℕ) :=
  (range d ×ˢ range d).filter (fun ab => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)

lemma dvd_quad_iff_mod_mem_badPairs (p : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    d ∣ a ^ 2 + p ^ 3 * b ^ 2 ↔ (a % d, b % d) ∈ badPairs p d := by
  unfold badPairs
  rw [mem_filter, mem_product, mem_range, mem_range]
  have hmod : (a ^ 2 + p ^ 3 * b ^ 2) % d = ((a % d) ^ 2 + p ^ 3 * (b % d) ^ 2) % d := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  constructor
  · intro h
    refine ⟨⟨Nat.mod_lt a hd, Nat.mod_lt b hd⟩, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h)
  · rintro ⟨_, h⟩
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd h)

lemma badPairs_card_prime {p l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hlp : ¬ l ∣ p)
    (hJ : J((-(p : ℤ)) | l) = 1) :
    (badPairs p l).card = 2 * l - 1 := by
  have : Fact l.Prime := ⟨hl⟩
  -- Transfer to ZMod l × ZMod l
  let S : Finset (ZMod l × ZMod l) :=
    Finset.univ.filter (fun ab => ab.1 ^ 2 + (p : ZMod l) ^ 3 * ab.2 ^ 2 = 0)
  have hcard_eq : (badPairs p l).card = S.card := by
    refine Finset.card_bij (fun ab _ => ((ab.1 : ZMod l), (ab.2 : ZMod l))) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at hab
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hz : ((a ^ 2 + p ^ 3 * b ^ 2 : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_eq_zero_iff _ l).mpr hab.2
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at h₁ h₂
      obtain ⟨ha, hb⟩ := Prod.mk.inj hEq
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h₁.1.1, ZMod.val_natCast_of_lt h₂.1.1] at ha'
      rw [ZMod.val_natCast_of_lt h₁.1.2, ZMod.val_natCast_of_lt h₂.1.2] at hb'
      exact Prod.ext ha' hb'
    · intro ⟨x, y⟩ hxy
      rw [mem_filter] at hxy
      refine ⟨(x.val, y.val), ?_, by simp⟩
      rw [badPairs, mem_filter, mem_product, mem_range, mem_range]
      refine ⟨⟨x.val_lt, y.val_lt⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hxy.2
  rw [hcard_eq]
  -- Pick s ∈ ZMod l with s^2 = -p^3
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r ^ 2 = -(p : ZMod l) := by
    rw [sq]; simpa using hr.symm
  set s : ZMod l := r * (p : ZMod l)
  have hs2 : s ^ 2 = -((p : ZMod l) ^ 3) := by
    dsimp only [s]
    calc (r * (p : ZMod l)) ^ 2 = r ^ 2 * (p : ZMod l) ^ 2 := by ring
      _ = -(p : ZMod l) * (p : ZMod l) ^ 2 := by rw [hr']
      _ = -((p : ZMod l) ^ 3) := by ring
  have hp0 : (p : ZMod l) ≠ 0 := fun h => hlp ((ZMod.natCast_eq_zero_iff p l).mp h)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs2
    have h3 : (p : ZMod l) ^ 3 = 0 := by linear_combination hs2
    exact hp0 (eq_zero_of_pow_eq_zero h3)
  have h20 : (2 : ZMod l) ≠ 0 := by
    intro h2
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h2)
    have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have := hl.two_le
    omega
  let Sp : Finset (ZMod l × ZMod l) := Finset.univ.image (fun b : ZMod l => (s * b, b))
  let Sm : Finset (ZMod l × ZMod l) := Finset.univ.image (fun b : ZMod l => (-(s * b), b))
  have hS_eq : S = Sp ∪ Sm := by
    ext ⟨a, b⟩
    simp only [S, Sp, Sm, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro h
      have hfac : (a - s * b) * (a + s * b) = 0 := by
        calc (a - s * b) * (a + s * b) = a ^ 2 - s ^ 2 * b ^ 2 := by ring
          _ = a ^ 2 + (p : ZMod l) ^ 3 * b ^ 2 := by rw [hs2]; ring
          _ = 0 := h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl ⟨b, Prod.ext (sub_eq_zero.mp h1).symm rfl⟩
      · exact Or.inr ⟨b, Prod.ext (eq_neg_of_add_eq_zero_left h2).symm rfl⟩
    · rintro (⟨b', hb'⟩ | ⟨b', hb'⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
        calc (s * b') ^ 2 + (p : ZMod l) ^ 3 * b' ^ 2 = (s ^ 2 + (p : ZMod l) ^ 3) * b' ^ 2 := by ring
          _ = 0 := by rw [hs2]; ring
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
        calc (-(s * b')) ^ 2 + (p : ZMod l) ^ 3 * b' ^ 2 = (s ^ 2 + (p : ZMod l) ^ 3) * b' ^ 2 := by ring
          _ = 0 := by rw [hs2]; ring
  have hSp : Sp.card = l := by
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]
  have hSm : Sm.card = l := by
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]
  have hinter : Sp ∩ Sm = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [Sp, Sm, mem_inter, mem_image, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b₁, ha1, hb1⟩, ⟨b₂, ha2, hb2⟩⟩
      rw [← hb1] at hb2
      rw [hb2] at ha2
      have h2sb : (2 : ZMod l) * s * b₁ = 0 := by
        have : s * b₁ = -(s * b₁) := ha1.trans ha2.symm
        linear_combination this
      have hb0 : b₁ = 0 := by
        rcases mul_eq_zero.mp h2sb with h2s | hb
        · exact absurd h2s (mul_ne_zero h20 hs0)
        · exact hb
      subst hb0
      exact ⟨by simpa using ha1.symm, by simpa using hb1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hadd := Finset.card_union_add_card_inter Sp Sm
  rw [← hS_eq, hSp, hSm, hinter, card_singleton] at hadd
  omega

lemma badPairs_card_mul (p : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    (badPairs p (m * n)).card = (badPairs p m).card * (badPairs p n).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun ab _ => ((ab.1 % m, ab.2 % m), (ab.1 % n, ab.2 % n))) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at hab
    rw [mem_product]
    exact ⟨(dvd_quad_iff_mod_mem_badPairs p hm a b).mp ((dvd_mul_right m n).trans hab.2),
      (dvd_quad_iff_mod_mem_badPairs p hn a b).mp ((dvd_mul_left n m).trans hab.2)⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at h₁ h₂
    obtain ⟨hm_eq, hn_eq⟩ := Prod.mk.inj hEq
    obtain ⟨ha_m, hb_m⟩ := Prod.mk.inj hm_eq
    obtain ⟨ha_n, hb_n⟩ := Prod.mk.inj hn_eq
    have ha : a₁ ≡ a₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha_m, ha_n⟩
    have hb : b₁ ≡ b₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hb_m, hb_n⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt h₁.1.1, Nat.mod_eq_of_lt h₂.1.1] at ha
    rw [Nat.ModEq, Nat.mod_eq_of_lt h₁.1.2, Nat.mod_eq_of_lt h₂.1.2] at hb
    exact Prod.ext ha hb
  · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ h
    rw [mem_product] at h
    have h1 := h.1; have h2 := h.2
    rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at h1 h2
    let ca := Nat.chineseRemainder hcop a₁ a₂
    let cb := Nat.chineseRemainder hcop b₁ b₂
    set a := ca.1 % (m * n)
    set b := cb.1 % (m * n)
    have ham : a % m = a₁ := by
      dsimp only [a]; rw [Nat.mod_mul_right_mod, show ca.1 % m = a₁ % m from ca.2.1, Nat.mod_eq_of_lt h1.1.1]
    have han : a % n = a₂ := by
      dsimp only [a]; rw [Nat.mod_mul_left_mod, show ca.1 % n = a₂ % n from ca.2.2, Nat.mod_eq_of_lt h2.1.1]
    have hbm : b % m = b₁ := by
      dsimp only [b]; rw [Nat.mod_mul_right_mod, show cb.1 % m = b₁ % m from cb.2.1, Nat.mod_eq_of_lt h1.1.2]
    have hbn : b % n = b₂ := by
      dsimp only [b]; rw [Nat.mod_mul_left_mod, show cb.1 % n = b₂ % n from cb.2.2, Nat.mod_eq_of_lt h2.1.2]
    refine ⟨(a, b), ?_, by simp [ham, han, hbm, hbn]⟩
    rw [badPairs, mem_filter, mem_product, mem_range, mem_range]
    refine ⟨⟨Nat.mod_lt _ (Nat.mul_pos hm hn), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩, ?_⟩
    have hdm : m ∣ a ^ 2 + p ^ 3 * b ^ 2 :=
      (dvd_quad_iff_mod_mem_badPairs p hm a b).mpr (by rw [ham, hbm]; exact h.1)
    have hdn : n ∣ a ^ 2 + p ^ 3 * b ^ 2 :=
      (dvd_quad_iff_mod_mem_badPairs p hn a b).mpr (by rw [han, hbn]; exact h.2)
    exact hcop.mul_dvd_of_dvd_of_dvd hdm hdn

lemma badPairs_card_sqfree {p : ℕ} {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ ¬ l ∣ p ∧ J((-(p : ℤ)) | l) = 1)
    {d : ℕ} (hsf : Squarefree d) (hdL : d.primeFactors ⊆ L) :
    ((badPairs p d).card : ℝ) = ∏ l ∈ d.primeFactors, (2 * (l : ℝ) - 1) := by
  have hd_eq := Nat.prod_primeFactors_of_squarefree hsf
  have hsub : ∀ s ⊆ L, ((badPairs p (∏ l ∈ s, l)).card : ℝ) = ∏ l ∈ s, (2 * (l : ℝ) - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp [badPairs]
    | insert q t hqt ih =>
      intro hsub'
      have hqL := hsub' (mem_insert_self q t)
      have ⟨hqp, hq3, hqnd, hqJ⟩ := hL q hqL
      have htL : t ⊆ L := fun x hx => hsub' (mem_insert_of_mem hx)
      have ht_pos : 0 < ∏ l ∈ t, l := Finset.prod_pos fun l hl => (hL l (htL hl)).1.pos
      have hcop : q.Coprime (∏ l ∈ t, l) :=
        Nat.Coprime.prod_right fun l hl =>
          (Nat.coprime_primes hqp (hL l (htL hl)).1).mpr fun heq => hqt (heq ▸ hl)
      rw [Finset.prod_insert hqt, Finset.prod_insert hqt,
        badPairs_card_mul p hqp.pos ht_pos hcop, Nat.cast_mul,
        badPairs_card_prime hqp (by omega) hqnd hqJ, ih htL]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast; ring
  rw [← hd_eq]
  simpa [primeFactors_prod_primes d.primeFactors (fun l hl => Nat.prime_of_mem_primeFactors hl)] using
    hsub d.primeFactors hdL

/-- 2D rectangle congruence count approximation. -/
lemma rect_count_approx (p A B d : ℕ) (hd : 0 < d) :
    let cnt := ((Icc 1 A ×ˢ Icc 1 B).filter (fun ab => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card
    let ω := (badPairs p d).card
    |(cnt : ℝ) - (A : ℝ) * (B : ℝ) * ((ω : ℝ) / ((d : ℝ) ^ 2))| ≤
      (ω : ℝ) * ((A : ℝ) / (d : ℝ) + (B : ℝ) / (d : ℝ) + 1) := by
  intro cnt ω
  have hlo : (A / d) * (B / d) * ω ≤ cnt := by
    have hcard : ((range (A / d) ×ˢ range (B / d)) ×ˢ badPairs p d).card = (A / d) * (B / d) * ω := by
      rw [card_product, card_product, card_range, card_range]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn
      (fun x => (x.1.1 * d + (if x.2.1 = 0 then d else x.2.1),
                 x.1.2 * d + (if x.2.2 = 0 then d else x.2.2))) ?_ ?_
    · intro ⟨⟨k₁, k₂⟩, ⟨r₁, r₂⟩⟩ hx
      rw [mem_coe, mem_product, mem_product, mem_range, mem_range] at hx
      obtain ⟨⟨hk1, hk2⟩, hr⟩ := hx
      have hr' := hr
      rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at hr'
      rw [mem_coe, mem_filter, mem_product, mem_Icc, mem_Icc]
      have hle1 : k₁ * d + (if r₁ = 0 then d else r₁) ≤ A := by
        have hdm := Nat.div_mul_le_self A d
        have hk : (k₁ + 1) * d ≤ (A / d) * d := Nat.mul_le_mul_right d hk1
        split_ifs <;> linarith
      have hle2 : k₂ * d + (if r₂ = 0 then d else r₂) ≤ B := by
        have hdm := Nat.div_mul_le_self B d
        have hk : (k₂ + 1) * d ≤ (B / d) * d := Nat.mul_le_mul_right d hk2
        split_ifs <;> linarith
      have hpos1 : 1 ≤ k₁ * d + (if r₁ = 0 then d else r₁) := by split_ifs <;> omega
      have hpos2 : 1 ≤ k₂ * d + (if r₂ = 0 then d else r₂) := by split_ifs <;> omega
      have hm1 : (k₁ * d + (if r₁ = 0 then d else r₁)) % d = r₁ := by
        split_ifs with h0
        · subst h0; rw [show k₁ * d + d = d * (k₁ + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'.1.1]
      have hm2 : (k₂ * d + (if r₂ = 0 then d else r₂)) % d = r₂ := by
        split_ifs with h0
        · subst h0; rw [show k₂ * d + d = d * (k₂ + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'.1.2]
      refine ⟨⟨⟨hpos1, hle1⟩, ⟨hpos2, hle2⟩⟩, (dvd_quad_iff_mod_mem_badPairs p hd _ _).mpr ?_⟩
      rwa [hm1, hm2]
    · intro ⟨⟨k₁, k₂⟩, ⟨r₁, r₂⟩⟩ h1 ⟨⟨k₁', k₂'⟩, ⟨r₁', r₂'⟩⟩ h2 hEq
      dsimp only at hEq
      rw [mem_coe, mem_product, mem_product, mem_range, mem_range] at h1 h2
      have hr1 := h1.2; have hr2 := h2.2
      rw [badPairs, mem_filter, mem_product, mem_range, mem_range] at hr1 hr2
      obtain ⟨he1, he2⟩ := Prod.mk.inj hEq
      have hm1 : (k₁ * d + (if r₁ = 0 then d else r₁)) % d = r₁ := by
        split_ifs with h0
        · subst h0; rw [show k₁ * d + d = d * (k₁ + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1.1.1]
      have hm1' : (k₁' * d + (if r₁' = 0 then d else r₁')) % d = r₁' := by
        split_ifs with h0
        · subst h0; rw [show k₁' * d + d = d * (k₁' + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2.1.1]
      have hm2 : (k₂ * d + (if r₂ = 0 then d else r₂)) % d = r₂ := by
        split_ifs with h0
        · subst h0; rw [show k₂ * d + d = d * (k₂ + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1.1.2]
      have hm2' : (k₂' * d + (if r₂' = 0 then d else r₂')) % d = r₂' := by
        split_ifs with h0
        · subst h0; rw [show k₂' * d + d = d * (k₂' + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2.1.2]
      have hr1_eq : r₁ = r₁' := by rw [← hm1, he1, hm1']
      have hr2_eq : r₂ = r₂' := by rw [← hm2, he2, hm2']
      subst hr1_eq; subst hr2_eq
      have hk1_eq : k₁ = k₁' := Nat.eq_of_mul_eq_mul_right hd (by omega)
      have hk2_eq : k₂ = k₂' := Nat.eq_of_mul_eq_mul_right hd (by omega)
      subst hk1_eq; subst hk2_eq; rfl
  have hhi : cnt ≤ (A / d + 1) * (B / d + 1) * ω := by
    have hcard : ((range (A / d + 1) ×ˢ range (B / d + 1)) ×ˢ badPairs p d).card =
        (A / d + 1) * (B / d + 1) * ω := by
      rw [card_product, card_product, card_range, card_range]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun ab => ((ab.1 / d, ab.2 / d), (ab.1 % d, ab.2 % d))) ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter, mem_product, mem_Icc, mem_Icc] at hab
      rw [mem_coe, mem_product, mem_product, mem_range, mem_range]
      exact ⟨⟨Nat.lt_succ_of_le (Nat.div_le_div_right hab.1.1.2),
        Nat.lt_succ_of_le (Nat.div_le_div_right hab.1.2.2)⟩,
        (dvd_quad_iff_mod_mem_badPairs p hd a b).mp hab.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
      obtain ⟨hd_eq, hm_eq⟩ := Prod.mk.inj hEq
      obtain ⟨ha_d, hb_d⟩ := Prod.mk.inj hd_eq
      obtain ⟨ha_m, hb_m⟩ := Prod.mk.inj hm_eq
      have ha : a₁ = a₂ := by rw [← Nat.div_add_mod a₁ d, ← Nat.div_add_mod a₂ d, ha_d, ha_m]
      have hb : b₁ = b₂ := by rw [← Nat.div_add_mod b₁ d, ← Nat.div_add_mod b₂ d, hb_d, hb_m]
      exact Prod.ext ha hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set x : ℝ := (A : ℝ) / d
  set x0 : ℝ := ((A / d : ℕ) : ℝ)
  set y : ℝ := (B : ℝ) / d
  set y0 : ℝ := ((B / d : ℕ) : ℝ)
  have hx0_nn : 0 ≤ x0 := Nat.cast_nonneg _
  have hy0_nn : 0 ≤ y0 := Nat.cast_nonneg _
  have hx_nn : 0 ≤ x := by positivity
  have hy_nn : 0 ≤ y := by positivity
  have hx_lo : x0 ≤ x := by
    dsimp only [x0, x]; rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self A d
  have hy_lo : y0 ≤ y := by
    dsimp only [y0, y]; rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self B d
  have hx_hi : x ≤ x0 + 1 := by
    dsimp only [x0, x]; rw [div_le_iff₀ hdR]
    have hnat : A ≤ (A / d + 1) * d := by
      have := Nat.div_add_mod A d; have := Nat.mod_lt A hd; nlinarith
    have hR : (A : ℝ) ≤ ((A / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hy_hi : y ≤ y0 + 1 := by
    dsimp only [y0, y]; rw [div_le_iff₀ hdR]
    have hnat : B ≤ (B / d + 1) * d := by
      have := Nat.div_add_mod B d; have := Nat.mod_lt B hd; nlinarith
    have hR : (B : ℝ) ≤ ((B / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hloR : x0 * y0 * (ω : ℝ) ≤ (cnt : ℝ) := by dsimp only [x0, y0]; exact_mod_cast hlo
  have hhiR : (cnt : ℝ) ≤ (x0 + 1) * (y0 + 1) * (ω : ℝ) := by
    dsimp only [x0, y0]
    have h1 : (cnt : ℝ) ≤ (((A / d + 1) * (B / d + 1) * ω : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at h1; exact h1
  have hmain_eq : (A : ℝ) * (B : ℝ) * ((ω : ℝ) / ((d : ℝ) ^ 2)) = x * y * (ω : ℝ) := by
    dsimp only [x, y]; field_simp [hdR.ne']
  rw [hmain_eq, abs_le]
  have hω_nn : (0 : ℝ) ≤ ω := Nat.cast_nonneg _
  have hdiff_lo : x * y - x0 * y0 ≤ x + y + 1 := by nlinarith
  have hdiff_hi : (x0 + 1) * (y0 + 1) - x * y ≤ x + y + 1 := by nlinarith
  constructor <;> nlinarith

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

/-- Main 2D Selberg sieve upper bound on rectangle `[1, A] × [1, B]`. -/
lemma rect_sifted_upper {p : ℕ} {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ ¬ l ∣ p ∧ J((-(p : ℤ)) | l) = 1)
    {A B D : ℕ} (hD : 1 ≤ D) :
    let U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    let SD : ℝ := ∑ e ∈ U, gS e
    let sifted := (Icc 1 A ×ˢ Icc 1 B).filter (fun ab => ∀ l ∈ L, ¬ l ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)
    (sifted.card : ℝ) ≤
      (A : ℝ) * (B : ℝ) / SD +
      ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by
  intro U SD sifted
  have hL3 : ∀ l ∈ L, 3 ≤ l := fun l hl => (hL l hl).2.1
  obtain ⟨hSD_pos, hlam1, hlam_le, hdiag⟩ := selberg_diag_and_lam hL3 hD
  set lam : ℕ → ℝ := fun d => (muS d / (fS d * SD)) * ∑ e ∈ U.filter (fun e => d ∣ e), gS e
  have h1U : 1 ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hD⟩, squarefree_one, by simp⟩
  -- Selberg majorant: 1_{sifted}(ab) ≤ (∑_{d ∈ U, d ∣ Q(ab)} lam d)^2
  have hpoint : ∀ ab ∈ Icc 1 A ×ˢ Icc 1 B,
      (if ab ∈ sifted then (1 : ℝ) else 0) ≤
        (∑ d ∈ U.filter (fun d => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2), lam d) ^ 2 := by
    intro ab hab
    by_cases hs : ab ∈ sifted
    · rw [if_pos hs]
      have hfilt : U.filter (fun d => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2) = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hdU, hdvd⟩
          by_contra hd1
          have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hdU).1).1
          obtain ⟨l, hlp, hld⟩ := Nat.exists_prime_and_dvd hd1
          have hl_mem : l ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hlp, hld, hd_pos.ne'⟩
          have hlL : l ∈ L := (mem_filter.mp hdU).2.2 hl_mem
          exact (mem_filter.mp hs).2 l hlL (hld.trans hdvd)
        · rintro rfl; exact ⟨h1U, one_dvd _⟩
      rw [hfilt, sum_singleton, hlam1]; norm_num
    · rw [if_neg hs]; positivity
  have hcard_le : (sifted.card : ℝ) ≤
      ∑ ab ∈ Icc 1 A ×ˢ Icc 1 B,
        (∑ d ∈ U.filter (fun d => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2), lam d) ^ 2 := by
    have h1 : (sifted.card : ℝ) = ∑ ab ∈ Icc 1 A ×ˢ Icc 1 B, if ab ∈ sifted then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have : (Icc 1 A ×ˢ Icc 1 B).filter (fun ab => ab ∈ sifted) = sifted := by
        ext ab; simp only [mem_filter, sifted]; tauto
      rw [this]; simp
    rw [h1]
    exact sum_le_sum hpoint
  -- Expand square and interchange sums
  have hexpand : ∑ ab ∈ Icc 1 A ×ˢ Icc 1 B,
        (∑ d ∈ U.filter (fun d => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2), lam d) ^ 2 =
      ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        (((Icc 1 A ×ˢ Icc 1 B).filter (fun ab => d₁.lcm d₂ ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) := by
    have hinner : ∀ ab ∈ Icc 1 A ×ˢ Icc 1 B,
        (∑ d ∈ U.filter (fun d => d ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2), lam d) ^ 2 =
        ∑ d₁ ∈ U, ∑ d₂ ∈ U,
          if d₁.lcm d₂ ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2 then lam d₁ * lam d₂ else 0 := by
      intro ab _
      rw [sq, Finset.sum_mul]
      conv_lhs => rw [Finset.sum_filter]
      refine sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2
      · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
        refine sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hlcm => h2 ((Nat.dvd_lcm_right d₁ d₂).trans hlcm))]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [if_neg (fun hlcm => h1 ((Nat.dvd_lcm_left d₁ d₂).trans hlcm))]
    rw [sum_congr rfl hinner, Finset.sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand] at hcard_le
  -- Split into main term and error term using rect_count_approx
  have hsplit : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        (((Icc 1 A ×ˢ Icc 1 B).filter (fun ab => d₁.lcm d₂ ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) ≤
      (A : ℝ) * (B : ℝ) * (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * fS (d₁.lcm d₂)) +
      ∑ d₁ ∈ U, ∑ d₂ ∈ U, ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun d₁ hd₁ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun d₂ hd₂ => ?_
    set m := d₁.lcm d₂
    have hd1_icc := (mem_filter.mp hd₁).1
    have hd1_sf := (mem_filter.mp hd₁).2.1
    have hd1_sub := (mem_filter.mp hd₁).2.2
    have hd2_icc := (mem_filter.mp hd₂).1
    have hd2_sf := (mem_filter.mp hd₂).2.1
    have hd2_sub := (mem_filter.mp hd₂).2.2
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1_sf.ne_zero hd2_sf.ne_zero)
    have hm_sf : Squarefree m := by
      -- lcm of two squarefree numbers is squarefree!
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have h1 : ¬ q ^ 2 ∣ d₁ := fun h => hq.not_isUnit (hd1_sf q (by rwa [sq] at h))
      have h2 : ¬ q ^ 2 ∣ d₂ := fun h => hq.not_isUnit (hd2_sf q (by rwa [sq] at h))
      have hpf1 : d₁.factorization q < 2 := by
        by_contra hge; push Not at hge
        exact h1 ((hq.pow_dvd_iff_le_factorization hd1_sf.ne_zero).mpr hge)
      have hpf2 : d₂.factorization q < 2 := by
        by_contra hge; push Not at hge
        exact h2 ((hq.pow_dvd_iff_le_factorization hd2_sf.ne_zero).mpr hge)
      have hpfm : 2 ≤ m.factorization q :=
        (hq.pow_dvd_iff_le_factorization hm_pos.ne').mp (by rwa [sq])
      have hlcm_f : m.factorization q = max (d₁.factorization q) (d₂.factorization q) := by
        dsimp only [m]
        rw [Nat.factorization_lcm hd1_sf.ne_zero hd2_sf.ne_zero, Finsupp.sup_apply]
      omega
    have hm_sub : m.primeFactors ⊆ L := by
      dsimp only [m]
      rw [primeFactors_lcm hd1_sf.ne_zero hd2_sf.ne_zero]
      exact Finset.union_subset hd1_sub hd2_sub
    have hω_eq : ((badPairs p m).card : ℝ) / ((m : ℝ) ^ 2) = fS m := by
      rw [badPairs_card_sqfree hL hm_sf hm_sub]
      have hm_prod : (m : ℝ) = ∏ l ∈ m.primeFactors, (l : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm_sf]
      unfold fS
      rw [Finset.prod_div_distrib, hm_prod, Finset.prod_pow]
    have happrox := rect_count_approx p A B m hm_pos
    dsimp only at happrox
    rw [hω_eq] at happrox
    have hlam1_le : |lam d₁| ≤ 1 := hlam_le d₁ hd₁
    have hlam2_le : |lam d₂| ≤ 1 := hlam_le d₂ hd₂
    have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
    have hω_le : ((badPairs p m).card : ℝ) ≤ (D : ℝ) ^ 4 := by
      have h1 : (badPairs p m).card ≤ m * m := by
        calc (badPairs p m).card ≤ (range m ×ˢ range m).card := Finset.card_filter_le _ _
          _ = m * m := by rw [card_product, card_range]
      have hm_le : m ≤ D * D := by
        have h1' : m ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (mem_Icc.mp hd1_icc).1 (mem_Icc.mp hd2_icc).1)
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        exact h1'.trans (Nat.mul_le_mul (mem_Icc.mp hd1_icc).2 (mem_Icc.mp hd2_icc).2)
      have h2 : m * m ≤ (D * D) * (D * D) := Nat.mul_le_mul hm_le hm_le
      have h3 : ((badPairs p m).card : ℝ) ≤ (((D * D) * (D * D) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have herr_le : ((badPairs p m).card : ℝ) * ((A : ℝ) / m + (B : ℝ) / m + 1) ≤
        ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by
      have hA : (A : ℝ) / m ≤ (A : ℝ) := div_le_self (Nat.cast_nonneg A) hm1
      have hB : (B : ℝ) / m ≤ (B : ℝ) := div_le_self (Nat.cast_nonneg B) hm1
      have hnn1 : 0 ≤ (A : ℝ) / m + (B : ℝ) / m + 1 := by positivity
      have hnn2 : 0 ≤ ((badPairs p m).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hdiff := (abs_le.mp happrox)
    have herr_abs : |lam d₁ * lam d₂ * ((((Icc 1 A ×ˢ Icc 1 B).filter (fun ab => m ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) -
        (A : ℝ) * (B : ℝ) * fS m)| ≤ ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by
      rw [abs_mul]
      calc |lam d₁ * lam d₂| * |((((Icc 1 A ×ˢ Icc 1 B).filter (fun ab => m ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) -
            (A : ℝ) * (B : ℝ) * fS m)|
          ≤ 1 * (((badPairs p m).card : ℝ) * ((A : ℝ) / m + (B : ℝ) / m + 1)) :=
              mul_le_mul hlam_prod happrox (abs_nonneg _) zero_le_one
        _ ≤ ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by linarith
    have hle_top := (abs_le.mp herr_abs).2
    linarith
  have hU_card : (U.card : ℝ) ≤ (D : ℝ) := by
    have h1 : U.card ≤ (Icc 1 D).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have h2 : U.card ≤ D := by omega
    exact_mod_cast h2
  have herr_sum : ∑ _d₁ ∈ U, ∑ _d₂ ∈ U, ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) ≤
      ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ ((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1) := by positivity
    have hsq : (U.card : ℝ) * (U.card : ℝ) ≤ (D : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      nlinarith
    have heq : (U.card : ℝ) * ((U.card : ℝ) * (((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1))) =
        ((U.card : ℝ) * (U.card : ℝ)) * (((D : ℝ) ^ 4) * ((A : ℝ) + (B : ℝ) + 1)) := by ring
    rw [heq]
    nlinarith
  rw [hdiag, ← div_eq_mul_inv] at hsplit
  linarith

end E1081Part2

namespace E1081Part3

open Finset BigOperators Real
open scoped NumberTheorySymbols Classical

/- ### Section 1: Tail of `∑ 1/n^2` and nonsquare prime-square divisibility -/

lemma sum_inv_sq_tail_le (L0 N : ℕ) (hL0 : 1 ≤ L0) :
    ∑ g ∈ Icc (L0 + 1) N, (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 1 / (L0 : ℝ) := by
  have hle : ∀ g ∈ Icc (L0 + 1) N, (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 1 / ((g : ℝ) - 1) - 1 / (g : ℝ) := by
    intro g hg
    have hg2 : (2 : ℝ) ≤ g := by
      have := (mem_Icc.mp hg).1; exact_mod_cast (by omega : 2 ≤ g)
    have h1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (g : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑ g ∈ Icc (L0 + 1) N, (1 : ℝ) / ((g : ℝ) ^ 2)
      ≤ ∑ g ∈ Icc (L0 + 1) N, (1 / ((g : ℝ) - 1) - 1 / (g : ℝ)) := sum_le_sum hle
    _ ≤ 1 / (L0 : ℝ) := by
      by_cases hLN : L0 + 1 ≤ N
      · obtain ⟨k, rfl⟩ : ∃ k, N = L0 + 1 + k := ⟨N - (L0 + 1), by omega⟩
        clear hle hLN
        have htel : ∑ g ∈ Icc (L0 + 1) (L0 + 1 + k), (1 / ((g : ℝ) - 1) - 1 / (g : ℝ)) =
            1 / (L0 : ℝ) - 1 / ((L0 + 1 + k : ℕ) : ℝ) := by
          induction k with
          | zero =>
            simp only [Nat.add_zero, Icc_self, sum_singleton]
            push_cast; ring
          | succ k ih =>
            rw [show L0 + 1 + (k + 1) = (L0 + 1 + k) + 1 by omega,
              sum_Icc_succ_top (by omega), ih]
            push_cast; ring
        rw [htel]
        have : (0 : ℝ) ≤ 1 / ((L0 + 1 + k : ℕ) : ℝ) := by positivity
        linarith
      · rw [Icc_eq_empty hLN, sum_empty]
        positivity

lemma sum_inv_sq_from_one_le_two (N : ℕ) :
    ∑ g ∈ Icc 1 N, (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ k =>
    have hsplit : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by
      ext g; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_tail_le 1 (k + 1) le_rfl
    norm_num at htail ⊢
    linarith

/-- If `l` is a prime with `¬ l ∣ q`, `J(-q | l) = -1`, and `l ∣ u^2 + q^3 * v^2`,
then `l^2 ∣ u^2 + q^3 * v^2`. -/
lemma sq_dvd_of_dvd_quad_nonsquare {q l u v : ℕ} (hl : l.Prime) (hlq : ¬ l ∣ q)
    (hJ : J((-(q : ℤ)) | l) = -1) (hdvd : l ∣ u ^ 2 + q ^ 3 * v ^ 2) :
    l ^ 2 ∣ u ^ 2 + q ^ 3 * v ^ 2 := by
  have : Fact l.Prime := ⟨hl⟩
  have hdvdZ : (l : ℤ) ∣ ((u : ℤ) ^ 2 - (-(q : ℤ)) * ((q * v : ℕ) : ℤ) ^ 2) := by
    have hcast : ((u : ℤ) ^ 2 - (-(q : ℤ)) * ((q * v : ℕ) : ℤ) ^ 2) =
        ((u ^ 2 + q ^ 3 * v ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcast]
    exact_mod_cast hdvd
  obtain ⟨huZ, hqvZ⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJ hdvdZ
  have hu : l ∣ u := Int.natCast_dvd_natCast.mp huZ
  have hqv : l ∣ q * v := Int.natCast_dvd_natCast.mp hqvZ
  have hv : l ∣ v := (hl.dvd_mul.mp hqv).resolve_left hlq
  obtain ⟨u0, rfl⟩ := hu
  obtain ⟨v0, rfl⟩ := hv
  refine ⟨u0 ^ 2 + q ^ 3 * v0 ^ 2, ?_⟩
  ring

/- ### Section 2: Counting coprime pairs with `l^2 ∣ a^2 + p^3 * b^2` -/

lemma card_mod_sq_solutions_le_two {p l b : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hlp : ¬ l ∣ p) (hlb : ¬ l ∣ b) :
    ((range (l ^ 2)).filter (fun a => l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card ≤ 2 := by
  set S := (range (l ^ 2)).filter (fun a => l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)
  rcases S.eq_empty_or_nonempty with hE | ⟨a₀, ha₀⟩
  · rw [hE, card_empty]; omega
  have ha₀_mem := mem_filter.mp ha₀
  have ha₀_lt : a₀ < l ^ 2 := mem_range.mp ha₀_mem.1
  have ha₀_dvd : l ^ 2 ∣ a₀ ^ 2 + p ^ 3 * b ^ 2 := ha₀_mem.2
  have hla₀ : ¬ l ∣ a₀ := by
    intro hdiv
    have hd1 : l ∣ a₀ ^ 2 + p ^ 3 * b ^ 2 := (dvd_pow_self l (by norm_num : 2 ≠ 0)).trans ha₀_dvd
    have hd2 : l ∣ a₀ ^ 2 := hdiv.trans (dvd_pow_self a₀ (by norm_num : 2 ≠ 0))
    have hd3 : l ∣ p ^ 3 * b ^ 2 := (Nat.dvd_add_right hd2).mp hd1
    rcases hl.dvd_mul.mp hd3 with hp3 | hb2
    · exact hlp (hl.dvd_of_dvd_pow hp3)
    · exact hlb (hl.dvd_of_dvd_pow hb2)
  -- Show S ⊆ {a₀, (l^2 - a₀) % l^2}
  have hsub : S ⊆ {a₀, (l ^ 2 - a₀) % l ^ 2} := by
    intro a ha
    have ha_mem := mem_filter.mp ha
    have ha_lt : a < l ^ 2 := mem_range.mp ha_mem.1
    have ha_dvd : l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2 := ha_mem.2
    have hdiff : ((l ^ 2 : ℕ) : ℤ) ∣ ((a : ℤ) - (a₀ : ℤ)) * ((a : ℤ) + (a₀ : ℤ)) := by
      have h1 : ((l ^ 2 : ℕ) : ℤ) ∣ ((a ^ 2 + p ^ 3 * b ^ 2 : ℕ) : ℤ) := by exact_mod_cast ha_dvd
      have h2 : ((l ^ 2 : ℕ) : ℤ) ∣ ((a₀ ^ 2 + p ^ 3 * b ^ 2 : ℕ) : ℤ) := by exact_mod_cast ha₀_dvd
      have h3 := dvd_sub h1 h2
      have heq : ((a ^ 2 + p ^ 3 * b ^ 2 : ℕ) : ℤ) - ((a₀ ^ 2 + p ^ 3 * b ^ 2 : ℕ) : ℤ) =
          ((a : ℤ) - (a₀ : ℤ)) * ((a : ℤ) + (a₀ : ℤ)) := by push_cast; ring
      rwa [heq] at h3
    have hnotboth : ¬ ((l : ℤ) ∣ ((a : ℤ) - (a₀ : ℤ)) ∧ (l : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ))) := by
      rintro ⟨hsub1, hadd1⟩
      have hsum : (l : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ)) - ((a : ℤ) - (a₀ : ℤ)) := dvd_sub hadd1 hsub1
      have h2a : (l : ℤ) ∣ ((2 * a₀ : ℕ) : ℤ) := by
        convert hsum using 1; push_cast; ring
      have h2aN : l ∣ 2 * a₀ := Int.natCast_dvd_natCast.mp h2a
      rcases hl.dvd_mul.mp h2aN with h2 | ha'
      · have := Nat.le_of_dvd (by norm_num) h2
        have := hl.two_le
        omega
      · exact hla₀ ha'
    have hprimeZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hor : ((l ^ 2 : ℕ) : ℤ) ∣ ((a : ℤ) - (a₀ : ℤ)) ∨
        ((l ^ 2 : ℕ) : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ)) := by
      have hl_dvd_prod : (l : ℤ) ∣ ((a : ℤ) - (a₀ : ℤ)) * ((a : ℤ) + (a₀ : ℤ)) :=
        (by exact_mod_cast dvd_pow_self l (by norm_num : 2 ≠ 0) : (l : ℤ) ∣ ((l ^ 2 : ℕ) : ℤ)).trans hdiff
      rcases hprimeZ.dvd_or_dvd hl_dvd_prod with h1 | h2
      · left
        have hcop : IsCoprime (l : ℤ) ((a : ℤ) + (a₀ : ℤ)) :=
          hprimeZ.coprime_iff_not_dvd.mpr (fun h => hnotboth ⟨h1, h⟩)
        have hcop2 : IsCoprime ((l : ℤ) ^ 2) ((a : ℤ) + (a₀ : ℤ)) := hcop.pow_left
        have hdiff' : (l : ℤ) ^ 2 ∣ ((a : ℤ) - (a₀ : ℤ)) * ((a : ℤ) + (a₀ : ℤ)) := by
          simpa using hdiff
        simpa using hcop2.dvd_of_dvd_mul_right hdiff'
      · right
        have hcop : IsCoprime (l : ℤ) ((a : ℤ) - (a₀ : ℤ)) :=
          hprimeZ.coprime_iff_not_dvd.mpr (fun h => hnotboth ⟨h, h2⟩)
        have hcop2 : IsCoprime ((l : ℤ) ^ 2) ((a : ℤ) - (a₀ : ℤ)) := hcop.pow_left
        have hdiff' : (l : ℤ) ^ 2 ∣ ((a : ℤ) - (a₀ : ℤ)) * ((a : ℤ) + (a₀ : ℤ)) := by
          simpa using hdiff
        simpa using hcop2.dvd_of_dvd_mul_left hdiff'
    rw [mem_insert, mem_singleton]
    rcases hor with hsub2 | hadd2
    · left
      obtain ⟨k, hk⟩ := hsub2
      have hk0 : k = 0 := by
        have hlt1 : -((l ^ 2 : ℕ) : ℤ) < (a : ℤ) - (a₀ : ℤ) := by omega
        have hlt2 : (a : ℤ) - (a₀ : ℤ) < ((l ^ 2 : ℕ) : ℤ) := by omega
        rw [hk] at hlt1 hlt2
        have hl2pos : (0 : ℤ) < ((l ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hl.pos 2
        nlinarith
      rw [hk0, mul_zero] at hk
      omega
    · right
      obtain ⟨k, hk⟩ := hadd2
      have ha0_pos : 0 < a₀ := by
        by_contra h0; push Not at h0
        have : a₀ = 0 := by omega
        subst this; exact hla₀ (dvd_zero l)
      have ha_pos : 0 < a := by
        by_contra h0; push Not at h0
        have : a = 0 := by omega
        subst this
        have h1 : l ∣ p ^ 3 * b ^ 2 := by
          have := (dvd_pow_self l (by norm_num : 2 ≠ 0)).trans ha_dvd
          simpa using this
        rcases hl.dvd_mul.mp h1 with hp3 | hb2
        · exact hlp (hl.dvd_of_dvd_pow hp3)
        · exact hlb (hl.dvd_of_dvd_pow hb2)
      have hk1 : k = 1 := by
        have hlt1 : (0 : ℤ) < (a : ℤ) + (a₀ : ℤ) := by omega
        have hlt2 : (a : ℤ) + (a₀ : ℤ) < 2 * ((l ^ 2 : ℕ) : ℤ) := by omega
        rw [hk] at hlt1 hlt2
        have hl2pos : (0 : ℤ) < ((l ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hl.pos 2
        nlinarith
      rw [hk1, mul_one] at hk
      have heq : a = l ^ 2 - a₀ := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  calc S.card ≤ ({a₀, (l ^ 2 - a₀) % l ^ 2} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma sq_divisor_pairs_card_le {p l A B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hlp : ¬ l ∣ p) :
    (((Icc 1 A ×ˢ Icc 1 B).filter
        (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) ≤
      2 * (B : ℝ) * ((A : ℝ) / ((l : ℝ) ^ 2) + 1) := by
  set T := (Icc 1 A ×ˢ Icc 1 B).filter
    (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)
  have hfiber : T.card = ∑ b ∈ Icc 1 B,
      ((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card := by
    rw [Finset.card_eq_sum_ones]
    have hrew : ∑ b ∈ Icc 1 B,
        ((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card =
        ∑ x ∈ (Icc 1 B).sigma (fun b => (Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)), 1 := by
      simp
    rw [hrew]
    refine Finset.sum_bij (fun ab _ => ⟨ab.2, ab.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [mem_filter, mem_product] at hab
      rw [mem_sigma, mem_filter]
      exact ⟨hab.1.2, hab.1.1, hab.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
      have hb : b₁ = b₂ := by simpa using congrArg Sigma.fst hEq
      subst hb
      have ha : a₁ = a₂ := by simpa using congrArg Sigma.snd hEq
      subst ha; rfl
    · intro ⟨b, a⟩ hba
      rw [mem_sigma, mem_filter] at hba
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hba.2.1, hba.1⟩, hba.2.2⟩, rfl⟩
    · intro _ _; rfl
  have hbound_b : ∀ b ∈ Icc 1 B,
      (((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card : ℝ) ≤
        2 * ((A : ℝ) / ((l : ℝ) ^ 2) + 1) := by
    intro b _
    by_cases hlb : l ∣ b
    · have hemp : (Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2) = ∅ := by
        ext a
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro _ hcop hdvd
        have h1 : l ∣ a ^ 2 + p ^ 3 * b ^ 2 := (dvd_pow_self l (by norm_num : 2 ≠ 0)).trans hdvd
        have h2 : l ∣ p ^ 3 * b ^ 2 := (hlb.trans (dvd_pow_self b (by norm_num : 2 ≠ 0))).trans (dvd_mul_left _ _)
        have ha : l ∣ a := hl.dvd_of_dvd_pow ((Nat.dvd_add_left h2).mp h1)
        have hg : l ∣ a.gcd b := Nat.dvd_gcd ha hlb
        rw [hcop.gcd_eq_one] at hg
        exact hl.ne_one (Nat.dvd_one.mp hg)
      rw [hemp, card_empty, Nat.cast_zero]
      positivity
    · set R := (range (l ^ 2)).filter (fun r => l ^ 2 ∣ r ^ 2 + p ^ 3 * b ^ 2)
      have hR_le : R.card ≤ 2 := card_mod_sq_solutions_le_two hl hl2 hlp hlb
      have hl2_pos : 0 < l ^ 2 := pow_pos hl.pos 2
      have hnat_le : ((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card ≤
          (A / l ^ 2 + 1) * R.card := by
        rw [← card_range (A / l ^ 2 + 1), ← card_product]
        refine Finset.card_le_card_of_injOn (fun a => (a / l ^ 2, a % l ^ 2)) ?_ ?_
        · intro a ha
          rw [mem_coe, mem_filter, mem_Icc] at ha
          rw [mem_coe, mem_product, mem_range, mem_filter, mem_range]
          refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2), Nat.mod_lt a hl2_pos, ?_⟩
          have hmod : (a ^ 2 + p ^ 3 * b ^ 2) % l ^ 2 = ((a % l ^ 2) ^ 2 + p ^ 3 * b ^ 2) % l ^ 2 := by
            simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
          exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd ha.2.2)
        · intro a₁ _ a₂ _ hEq
          obtain ⟨hd, hm⟩ := Prod.mk.inj hEq
          rw [← Nat.div_add_mod a₁ (l ^ 2), ← Nat.div_add_mod a₂ (l ^ 2), hd, hm]
      have hcast : (((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card : ℝ) ≤
          (((A / l ^ 2 : ℕ) : ℝ) + 1) * (R.card : ℝ) := by
        have h1 : (((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card : ℝ) ≤
            (((A / l ^ 2 + 1) * R.card : ℕ) : ℝ) := by exact_mod_cast hnat_le
        push_cast at h1; exact h1
      have hdiv_le : ((A / l ^ 2 : ℕ) : ℝ) ≤ (A : ℝ) / ((l : ℝ) ^ 2) := by
        have hlR : (0 : ℝ) < (l : ℝ) ^ 2 := by exact_mod_cast pow_pos hl.pos 2
        rw [le_div_iff₀ hlR]
        exact_mod_cast Nat.div_mul_le_self A (l ^ 2)
      have hR_leR : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_le
      have hnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  calc (T.card : ℝ)
      = ∑ b ∈ Icc 1 B, (((Icc 1 A).filter (fun a => a.Coprime b ∧ l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2)).card : ℝ) := by
          rw [hfiber, Nat.cast_sum]
    _ ≤ ∑ _b ∈ Icc 1 B, (2 * ((A : ℝ) / ((l : ℝ) ^ 2) + 1)) := sum_le_sum hbound_b
    _ = (B : ℝ) * (2 * ((A : ℝ) / ((l : ℝ) ^ 2) + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
    _ = 2 * (B : ℝ) * ((A : ℝ) / ((l : ℝ) ^ 2) + 1) := by ring

/- ### Section 3: Three-way decomposition of `S(p) ∩ S(q)` -/

lemma pair_inter_three_way_bound {x : ℝ} (hx : 1 ≤ x) {p q L0 : ℕ}
    (hp : 0 < p) (hL0 : 1 ≤ L0)
    {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ L0 < l ∧ ¬ l ∣ p ∧ ¬ l ∣ q ∧ J((-(q : ℤ)) | l) = -1) :
    let S (r : ℕ) := (Icc 1 (Nat.floor x)).filter fun n =>
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + r ^ 3 * v ^ 2
    let Ag (g : ℕ) := Nat.floor (Real.sqrt x / (g : ℝ))
    let Bg (g : ℕ) := Nat.floor (Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ))
    let sifted (g : ℕ) := (Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
      (fun ab => ∀ l ∈ L, ¬ l ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)
    (((S p ∩ S q).card : ℝ)) ≤
      (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * (1 / (L0 : ℝ)) +
      (∑ g ∈ Icc 1 L0, ∑ l ∈ L, (2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1))) +
      (∑ g ∈ Icc 1 L0, ((sifted g).card : ℝ)) := by
  intro S Ag Bg sifted
  set Gmax := Nat.floor (Real.sqrt x)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hx0 : 0 ≤ x := by linarith
  -- Map each n ∈ S p ∩ S q to a triple (g, a, b) with g = gcd(u, v), a = u/g, b = v/g
  -- First show every n ∈ S p ∩ S q belongs to one of three Finsets of numbers:
  let f : ℕ × (ℕ × ℕ) → ℕ := fun gab => gab.1 ^ 2 * (gab.2.1 ^ 2 + p ^ 3 * gab.2.2 ^ 2)
  let T1 : Finset (ℕ × (ℕ × ℕ)) :=
    (Icc (L0 + 1) Gmax).biUnion fun g => (Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).image (fun ab => (g, ab))
  let T2 : Finset (ℕ × (ℕ × ℕ)) :=
    (Icc 1 L0).biUnion fun g =>
      L.biUnion fun l =>
        ((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
          (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).image (fun ab => (g, ab))
  let T3 : Finset (ℕ × (ℕ × ℕ)) :=
    (Icc 1 L0).biUnion fun g => (sifted g).image (fun ab => (g, ab))
  have hcover : S p ∩ S q ⊆ (T1 ∪ T2 ∪ T3).image f := by
    intro n hn
    rw [mem_inter] at hn
    dsimp only [S] at hn
    obtain ⟨hn_icc, u, v, hu, hv, hn_p⟩ := mem_filter.mp hn.1
    obtain ⟨_, u', v', _, _, hn_q⟩ := mem_filter.mp hn.2
    have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (mem_Icc.mp hn_icc).2
    set g := u.gcd v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
    set a := u / g
    set b := v / g
    have hga : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
    have hgb : g * b = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hga; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hgb; omega
    have hab_cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
    have hfn : f (g, (a, b)) = n := by
      dsimp only [f]
      rw [hn_p, ← hga, ← hgb]; ring
    have hu_le : (u : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg u) hx0]
      have h1 : (u ^ 2 : ℕ) ≤ n := by omega
      have h2 : ((u : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hv_le : (v : ℝ) ≤ Real.sqrt (x / ((p : ℝ) ^ 3)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg v) (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      have h1 : p ^ 3 * v ^ 2 ≤ n := by omega
      have h2 : ((p : ℝ) ^ 3) * ((v : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hg_le_Gmax : g ≤ Gmax := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg x)]
      have : (g : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)
      linarith
    have ha_le : a ≤ Ag g := by
      rw [Nat.le_floor_iff (by positivity)]
      rw [le_div_iff₀ (by exact_mod_cast hg_pos)]
      have : (a : ℝ) * (g : ℝ) = (u : ℝ) := by exact_mod_cast (mul_comm a g ▸ hga)
      linarith
    have hb_le : b ≤ Bg g := by
      rw [Nat.le_floor_iff (by positivity)]
      rw [le_div_iff₀ (by exact_mod_cast hg_pos)]
      have : (b : ℝ) * (g : ℝ) = (v : ℝ) := by exact_mod_cast (mul_comm b g ▸ hgb)
      linarith
    rw [mem_image]
    refine ⟨(g, (a, b)), ?_, hfn⟩
    rw [mem_union, mem_union]
    by_cases hgL : L0 < g
    · left; left
      rw [mem_biUnion]
      refine ⟨g, mem_Icc.mpr ⟨by omega, hg_le_Gmax⟩, mem_image.mpr ⟨(a, b), ?_, rfl⟩⟩
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩
    · push Not at hgL
      by_cases hex : ∃ l ∈ L, l ∣ a ^ 2 + p ^ 3 * b ^ 2
      · left; right
        obtain ⟨l, hlL, hldvd⟩ := hex
        obtain ⟨hlp', _, hL0l, _, hlq, hlJ⟩ := hL l hlL
        have hln : l ∣ u' ^ 2 + q ^ 3 * v' ^ 2 := by
          rw [← hn_q, ← hfn]; exact hldvd.trans (dvd_mul_left _ _)
        have hl2n : l ^ 2 ∣ g ^ 2 * (a ^ 2 + p ^ 3 * b ^ 2) := by
          rw [show g ^ 2 * (a ^ 2 + p ^ 3 * b ^ 2) = u' ^ 2 + q ^ 3 * v' ^ 2 by rw [← hn_q, ← hfn]]
          exact sq_dvd_of_dvd_quad_nonsquare hlp' hlq hlJ hln
        have hlg_cop : l.Coprime g :=
          hlp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg_pos (by omega))
        have hl2_dvd : l ^ 2 ∣ a ^ 2 + p ^ 3 * b ^ 2 :=
          ((hlg_cop.pow_left 2).pow_right 2).dvd_of_dvd_mul_left hl2n
        rw [mem_biUnion]
        refine ⟨g, mem_Icc.mpr ⟨hg_pos, hgL⟩, mem_biUnion.mpr ⟨l, hlL, mem_image.mpr ⟨(a, b), ?_, rfl⟩⟩⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩,
          hab_cop, hl2_dvd⟩
      · right
        push Not at hex
        rw [mem_biUnion]
        refine ⟨g, mem_Icc.mpr ⟨hg_pos, hgL⟩, mem_image.mpr ⟨(a, b), ?_, rfl⟩⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, hex⟩
  -- Bound cardinalities of T1, T2, T3
  have hcard_le : (S p ∩ S q).card ≤ T1.card + T2.card + T3.card := by
    calc (S p ∩ S q).card ≤ ((T1 ∪ T2 ∪ T3).image f).card := Finset.card_le_card hcover
      _ ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_image_le
      _ ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
      _ ≤ T1.card + T2.card + T3.card := by linarith [Finset.card_union_le T1 T2]
  have hT1 : (T1.card : ℝ) ≤ (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * (1 / (L0 : ℝ)) := by
    have h1 : T1.card ≤ ∑ g ∈ Icc (L0 + 1) Gmax, (Ag g) * (Bg g) := by
      calc T1.card ≤ ∑ g ∈ Icc (L0 + 1) Gmax,
              ((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).image (fun ab => (g, ab))).card := Finset.card_biUnion_le
        _ ≤ ∑ g ∈ Icc (L0 + 1) Gmax, (Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ g ∈ Icc (L0 + 1) Gmax, (Ag g) * (Bg g) := by
              refine sum_congr rfl fun g _ => ?_
              rw [card_product, Nat.card_Icc, Nat.card_Icc]
              simp
    have h1R : (T1.card : ℝ) ≤ ∑ g ∈ Icc (L0 + 1) Gmax, ((Ag g : ℝ) * (Bg g : ℝ)) := by
      exact_mod_cast h1
    have hprod_sqrt : Real.sqrt x * Real.sqrt (x / ((p : ℝ) ^ 3)) = x / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [Real.sqrt_div hx0, ← mul_div_assoc, Real.mul_self_sqrt hx0]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hpR.le]
      norm_num
    have h2 : ∑ g ∈ Icc (L0 + 1) Gmax, ((Ag g : ℝ) * (Bg g : ℝ)) ≤
        ∑ g ∈ Icc (L0 + 1) Gmax, (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
      refine sum_le_sum fun g hg => ?_
      have hgpos : (0 : ℝ) < g := by
        have := (mem_Icc.mp hg).1; exact_mod_cast (by omega : 0 < g)
      have hA : (Ag g : ℝ) ≤ Real.sqrt x / (g : ℝ) := Nat.floor_le (by positivity)
      have hB : (Bg g : ℝ) ≤ Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ) := Nat.floor_le (by positivity)
      calc (Ag g : ℝ) * (Bg g : ℝ)
          ≤ (Real.sqrt x / (g : ℝ)) * (Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ)) :=
              mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
        _ = (Real.sqrt x * Real.sqrt (x / ((p : ℝ) ^ 3))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by ring
        _ = (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by rw [hprod_sqrt]
    rw [← Finset.mul_sum] at h2
    calc (T1.card : ℝ)
        ≤ (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ∑ g ∈ Icc (L0 + 1) Gmax, (1 : ℝ) / ((g : ℝ) ^ 2) := h1R.trans h2
      _ ≤ (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * (1 / (L0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L0 Gmax hL0) (by positivity)
  have hT2 : (T2.card : ℝ) ≤
      ∑ g ∈ Icc 1 L0, ∑ l ∈ L, (2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1)) := by
    have h1 : T2.card ≤ ∑ g ∈ Icc 1 L0, ∑ l ∈ L,
        ((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
          (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card := by
      calc T2.card ≤ ∑ g ∈ Icc 1 L0, (L.biUnion fun l =>
              ((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
                (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).image (fun ab => (g, ab))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ g ∈ Icc 1 L0, ∑ l ∈ L,
              (((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
                (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).image (fun ab => (g, ab))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ g ∈ Icc 1 L0, ∑ l ∈ L,
              ((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
                (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have h1R : (T2.card : ℝ) ≤ ∑ g ∈ Icc 1 L0, ∑ l ∈ L,
        (((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
          (fun ab => ab.1.Coprime ab.2 ∧ l ^ 2 ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) := by
      exact_mod_cast h1
    refine h1R.trans (sum_le_sum fun g _ => sum_le_sum fun l hl => ?_)
    obtain ⟨hlp', hl3, _, hlndp, _, _⟩ := hL l hl
    exact sq_divisor_pairs_card_le hlp' (by omega) hlndp
  have hT3 : (T3.card : ℝ) ≤ ∑ g ∈ Icc 1 L0, ((sifted g).card : ℝ) := by
    have h1 : T3.card ≤ ∑ g ∈ Icc 1 L0, (sifted g).card := by
      calc T3.card ≤ ∑ g ∈ Icc 1 L0, ((sifted g).image (fun ab => (g, ab))).card := Finset.card_biUnion_le
        _ ≤ ∑ g ∈ Icc 1 L0, (sifted g).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact_mod_cast h1
  have hcardR : ((S p ∩ S q).card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) + (T3.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

end E1081Part3

/- ### Part 4: Quantitative assembly, sifting prime selection, and proof of H2 -/

namespace E1081Part4

open Finset BigOperators Real
open E1081Part1 E1081Part2 E1081Part3
open scoped NumberTheorySymbols Classical

noncomputable def betaConst : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 / 3

lemma betaConst_bounds : 0 < betaConst ∧ betaConst < 3 / 8 := by
  unfold betaConst
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hpow_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 16 / 10 := by
    have h3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (16 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have : (16 / 10 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  exact ⟨by positivity, by nlinarith⟩

lemma alpha_plus_bound : Erdos1081.alpha + 1 / 100 < 22 / 100 := by
  unfold Erdos1081.alpha
  have hpow_gt : (79 / 100 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h3 : (79 / 100 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (79 / 100 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 3
    linarith
  linarith

lemma log_le_div_500 {t : ℝ} (ht : 20000 ≤ t) : Real.log t ≤ t / 500 := by
  have h1 : Real.log (t / 1000) ≤ t / 1000 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h2 : Real.log 1000 ≤ 7 := by
    have hle : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by norm_num) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [Real.log_two_lt_d9]
  have hsplit : Real.log t = Real.log (t / 1000) + Real.log 1000 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    congr 1; ring
  linarith

lemma exp_ge_pow4 {s : ℝ} (hs : 0 ≤ s) : s ^ 4 / 24 ≤ Real.exp s := by
  have h1 := Real.sum_le_exp_of_nonneg hs 5
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  have h0 : 0 ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by positivity
  linarith

lemma exp_one_div_2000_le : Real.exp (1 / 2000) ≤ 1001 / 1000 := by
  have h3 : (1 : ℝ) - 1 / 2000 ≤ Real.exp (-(1 / 2000)) := by
    linarith [Real.add_one_le_exp (-(1 / 2000 : ℝ))]
  rw [Real.exp_neg] at h3
  have h4 : Real.exp (1 / 2000) ≤ (1 - 1 / 2000 : ℝ)⁻¹ :=
    (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h3
  have h5 : ((1 : ℝ) - 1 / 2000)⁻¹ ≤ 1001 / 1000 := by norm_num
  linarith

lemma basic_scale_bounds {x : ℝ} (hx : Real.exp (Real.exp 20000) ≤ x) :
    let u := Real.log x
    let t := Real.log u
    0 < x ∧ 1 ≤ x ∧ 0 < u ∧ 20000 ≤ t ∧ (10 ^ 15 : ℝ) ≤ u ∧
    (10 ^ 11 : ℝ) * t ≤ u ∧ u ^ betaConst ≤ u ∧ Real.log t ≤ t / 500 := by
  intro u t
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (Real.exp_nonneg _)).trans hx
  have hu_ge : Real.exp 20000 ≤ u := by
    dsimp only [u]; rw [← Real.log_exp (Real.exp 20000)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hu_pos : 0 < u := (Real.exp_pos _).trans_le hu_ge
  have ht_ge : 20000 ≤ t := by
    dsimp only [t]; rw [← Real.log_exp 20000]
    exact Real.log_le_log (Real.exp_pos _) hu_ge
  have hu_gt_t4 : t ^ 4 / 24 ≤ u := by
    have h := exp_ge_pow4 (by linarith : (0 : ℝ) ≤ t)
    dsimp only [t] at h; rwa [Real.exp_log hu_pos] at h
  have ht2 : (4 * 10 ^ 8 : ℝ) ≤ t ^ 2 := by nlinarith only [ht_ge]
  have ht3 : (8 * 10 ^ 12 : ℝ) ≤ t ^ 3 := by
    have : t ^ 3 = t * t ^ 2 := by ring
    nlinarith only [ht_ge, ht2, this]
  have ht4 : (16 * 10 ^ 16 : ℝ) ≤ t ^ 4 := by
    have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    nlinarith only [ht2, this]
  have hu_ge_1e15 : (10 ^ 15 : ℝ) ≤ u := by linarith only [hu_gt_t4, ht4]
  have hu_ge_t : (10 ^ 11 : ℝ) * t ≤ u := by
    have : t ^ 4 = t * t ^ 3 := by ring
    nlinarith only [hu_gt_t4, ht3, ht_ge, this]
  have hbeta := betaConst_bounds
  have hy_le_u : u ^ betaConst ≤ u := by
    conv_rhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge_1e15]) (by linarith only [hbeta.2])
  exact ⟨hx_pos, hx_ge1, hu_pos, ht_ge, hu_ge_1e15, hu_ge_t, hy_le_u, log_le_div_500 ht_ge⟩

/-- Parameter & Mertens bounds on primes in `(L0, z0]` for `x ≥ exp(exp 20000)`. -/
lemma mertens_window_bounds {x : ℝ} (hx : Real.exp (Real.exp 20000) ≤ x) :
    let u := Real.log x
    let t := Real.log u
    let L0 := Nat.floor (u ^ 2)
    let z0 := Nat.floor (Real.exp (u / (210 * t)))
    100 ≤ L0 ∧ 2 * u ^ betaConst < (L0 : ℝ) ∧ 100 ≤ z0 ∧ L0 < z0 ∧
    Real.log (Real.log (z0 : ℝ)) ≤ t ∧
    (990 / 1000 : ℝ) * t ≤ ∑ l ∈ (Nat.primesBelow (z0 + 1)).filter (fun l => L0 < l), (1 : ℝ) / (l : ℝ) := by
  intro u t L0 z0
  obtain ⟨_, _, hu_pos, ht_ge, hu_ge_1e15, hu_ge_t, hy_le_u, hlogt⟩ := basic_scale_bounds hx
  change 0 < u at hu_pos
  change 20000 ≤ t at ht_ge
  change (10 ^ 15 : ℝ) ≤ u at hu_ge_1e15
  change (10 ^ 11 : ℝ) * t ≤ u at hu_ge_t
  change u ^ betaConst ≤ u at hy_le_u
  change Real.log t ≤ t / 500 at hlogt
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hL0_ge : 100 ≤ L0 := by
    rw [Nat.le_floor_iff (by positivity)]; push_cast; nlinarith only [hu_ge_1e15]
  have hL0_gt_2y : 2 * u ^ betaConst < (L0 : ℝ) := by
    have hfl : u ^ 2 - 1 < (L0 : ℝ) := Nat.sub_one_lt_floor (u ^ 2)
    nlinarith only [hu_ge_1e15, hy_le_u, hfl]
  have hL0_le : (L0 : ℝ) ≤ u ^ 2 := Nat.floor_le (by positivity)
  have hu_div_ge : 1000 ≤ u / (210 * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hu_ge_t, ht_pos]
  have hz0_ge : 100 ≤ z0 := by
    rw [Nat.le_floor_iff (Real.exp_nonneg _)]; push_cast
    linarith only [Real.add_one_le_exp (u / (210 * t)), hu_div_ge]
  have hz0_le : (z0 : ℝ) ≤ Real.exp (u / (210 * t)) := Nat.floor_le (Real.exp_nonneg _)
  have hz0_lo : Real.exp (u / (211 * t)) ≤ (z0 : ℝ) := by
    have hfl : Real.exp (u / (210 * t)) - 1 < (z0 : ℝ) := Nat.sub_one_lt_floor _
    have hratio : Real.exp (u / (210 * t)) =
        Real.exp (u / (211 * t)) * Real.exp (u / (210 * 211 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp1 : 2 ≤ Real.exp (u / (210 * 211 * t)) := by
      have h1 : 1 ≤ u / (210 * 211 * t) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hu_ge_t, ht_pos]
      linarith only [Real.add_one_le_exp (u / (210 * 211 * t)), h1]
    have hexp2 : 1 ≤ Real.exp (u / (211 * t)) := Real.one_le_exp (by positivity)
    nlinarith only [hfl, hratio, hexp1, hexp2]
  have hlogz0_ge : u / (211 * t) ≤ Real.log (z0 : ℝ) := by
    rw [← Real.log_exp (u / (211 * t))]
    exact Real.log_le_log (Real.exp_pos _) hz0_lo
  have hlogz0_le : Real.log (z0 : ℝ) ≤ u / (210 * t) := by
    rw [← Real.log_exp (u / (210 * t))]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < z0)) hz0_le
  have hloglogz0_ge : (997 / 1000 : ℝ) * t ≤ Real.log (Real.log (z0 : ℝ)) := by
    have h1 : Real.log (u / (211 * t)) ≤ Real.log (Real.log (z0 : ℝ)) :=
      Real.log_le_log (by positivity) hlogz0_ge
    rw [Real.log_div hu_pos.ne' (by positivity), Real.log_mul (by norm_num) ht_pos.ne'] at h1
    have hlog211 : Real.log 211 ≤ 6 := by
      have h := Real.log_le_log (by norm_num) (show (211 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num)
      rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
    have ht_eq : Real.log u = t := rfl
    linarith only [h1, hlog211, hlogt, ht_ge, ht_eq]
  have hloglogz0_le : Real.log (Real.log (z0 : ℝ)) ≤ t := by
    have h1 : Real.log (z0 : ℝ) ≤ u := by
      have : u / (210 * t) ≤ u := div_le_self hu_pos.le (by linarith only [ht_ge])
      linarith only [hlogz0_le, this]
    exact Real.log_le_log (lt_of_lt_of_le (by positivity) hlogz0_ge) h1
  have hloglogL0_le : Real.log (Real.log (L0 : ℝ)) ≤ t / 400 := by
    have h1 : Real.log (L0 : ℝ) ≤ 2 * t := by
      have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < L0)) hL0_le
      rw [Real.log_pow] at hle; push_cast at hle; exact hle
    have hL0_gt1 : 0 < Real.log (L0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L0))
    have h2 : Real.log (Real.log (L0 : ℝ)) ≤ Real.log (2 * t) := Real.log_le_log hL0_gt1 h1
    rw [Real.log_mul (by norm_num) ht_pos.ne'] at h2
    linarith only [h2, hlogt, ht_ge, Real.log_two_lt_d9]
  have hL0_lt_z0 : L0 < z0 := by
    have hu_gt_t4 : t ^ 4 / 24 ≤ u := by
      have h := exp_ge_pow4 (by linarith only [ht_ge] : (0 : ℝ) ≤ t)
      dsimp only [t] at h; rwa [Real.exp_log hu_pos] at h
    have h4 : (24 * 211 ^ 4 : ℝ) * t ^ 4 < u ^ 2 := by
      have ht4_pos : 0 < t ^ 4 := by positivity
      have hu2_ge : (10 ^ 15 : ℝ) * (t ^ 4 / 24) ≤ u ^ 2 := by
        have : u ^ 2 = u * u := sq u
        nlinarith only [hu_ge_1e15, hu_gt_t4, ht4_pos, this]
      linarith only [hu2_ge, ht4_pos]
    have h5 : u ^ 2 < (u / (211 * t)) ^ 4 / 24 := by
      rw [div_pow, div_div, lt_div_iff₀ (by positivity)]
      have heq1 : (211 * t) ^ 4 * 24 = (24 * 211 ^ 4) * t ^ 4 := by ring
      have heq2 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      have hu2_pos : 0 < u ^ 2 := by positivity
      rw [heq1, heq2]; nlinarith only [h4, hu2_pos]
    have h3 : (u / (211 * t)) ^ 4 / 24 ≤ Real.exp (u / (211 * t)) := exp_ge_pow4 (by positivity)
    have h1 : (L0 : ℝ) < (z0 : ℝ) := by linarith only [hL0_le, h5, h3, hz0_lo]
    exact_mod_cast h1
  set Pz := Nat.primesBelow (z0 + 1)
  set PL := Nat.primesBelow (L0 + 1)
  set Pmid := Pz.filter (fun l => L0 < l)
  have hPmid_eq : Pz \ PL = Pmid := by
    ext l
    simp only [Pmid, Pz, PL, mem_sdiff, mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hlt, hlp⟩, hnot⟩
      refine ⟨⟨hlt, hlp⟩, ?_⟩
      by_contra hle; push Not at hle
      exact hnot ⟨Nat.lt_succ_of_le hle, hlp⟩
    · rintro ⟨⟨hlt, hlp⟩, hgt⟩
      exact ⟨⟨hlt, hlp⟩, fun h => by omega⟩
  have hPL_sub : PL ⊆ Pz := fun l hl => by
    rw [Nat.mem_primesBelow] at hl ⊢; exact ⟨by omega, hl.2⟩
  have hsum_mid_ge : (990 / 1000 : ℝ) * t ≤ ∑ l ∈ Pmid, (1 : ℝ) / (l : ℝ) := by
    have hlow := mertens_lower z0 (by omega)
    have hhi := mertens_upper L0 (by omega)
    have hdiff : ∑ l ∈ Pz, (1 : ℝ) / (l : ℝ) - ∑ l ∈ PL, (1 : ℝ) / (l : ℝ) =
        ∑ l ∈ Pmid, (1 : ℝ) / (l : ℝ) := by
      rw [← hPmid_eq, ← Finset.sum_sdiff hPL_sub]; ring
    linarith only [hlow, hhi, hdiff, hloglogz0_ge, hloglogL0_le, ht_ge]
  exact ⟨hL0_ge, hL0_gt_2y, hz0_ge, hL0_lt_z0, hloglogz0_le, hsum_mid_ge⟩

/-- Given `x ≥ exp(exp 20000)` and distinct primes `p, q ≡ 3 (mod 4)` in `[y, 2y]`,
at least one orientation `(p', q') ∈ {(p, q), (q, p)}` admits a sifting prime set `L ⊆ (L0, z0]`
with `0.485 * t ≤ ∑_{l ∈ L} gS(l) ≤ 4.25 * t`. -/
lemma exists_good_sifting_primes {x : ℝ} (hx : Real.exp (Real.exp 20000) ≤ x)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hpq : p ≠ q)
    (hp_hi : (p : ℝ) ≤ 2 * Real.log x ^ betaConst)
    (hq_hi : (q : ℝ) ≤ 2 * Real.log x ^ betaConst) :
    let u := Real.log x
    let t := Real.log u
    let L0 := Nat.floor (u ^ 2)
    let z0 := Nat.floor (Real.exp (u / (210 * t)))
    ∃ L : Finset ℕ,
      (∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ L0 < l ∧ l ≤ z0) ∧
      ((∀ l ∈ L, ¬ l ∣ p ∧ ¬ l ∣ q ∧ J((-(p : ℤ)) | l) = 1 ∧ J((-(q : ℤ)) | l) = -1) ∨
       (∀ l ∈ L, ¬ l ∣ q ∧ ¬ l ∣ p ∧ J((-(q : ℤ)) | l) = 1 ∧ J((-(p : ℤ)) | l) = -1)) ∧
      (485 / 1000 : ℝ) * t ≤ ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ∧
      ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ≤ (425 / 100 : ℝ) * t := by
  intro u t L0 z0
  obtain ⟨_, _, hu_pos, ht_ge, hu_ge_1e15, _, hy_le_u, hlogt⟩ := basic_scale_bounds hx
  obtain ⟨hL0_ge, hL0_gt_2y, hz0_ge, _, hloglogz0_le, hsum_mid_ge⟩ := mertens_window_bounds hx
  change 0 < u at hu_pos
  change 20000 ≤ t at ht_ge
  change (10 ^ 15 : ℝ) ≤ u at hu_ge_1e15
  change u ^ betaConst ≤ u at hy_le_u
  change Real.log t ≤ t / 500 at hlogt
  change 100 ≤ L0 at hL0_ge
  change 2 * u ^ betaConst < (L0 : ℝ) at hL0_gt_2y
  change 100 ≤ z0 at hz0_ge
  change Real.log (Real.log (z0 : ℝ)) ≤ t at hloglogz0_le
  change (990 / 1000 : ℝ) * t ≤ ∑ l ∈ (Nat.primesBelow (z0 + 1)).filter (fun l => L0 < l), (1 : ℝ) / (l : ℝ) at hsum_mid_ge
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hz0_le : (z0 : ℝ) ≤ Real.exp (u / (210 * t)) := Nat.floor_le (Real.exp_nonneg _)
  set Pz := Nat.primesBelow (z0 + 1)
  set Pmid := Pz.filter (fun l => L0 < l)
  set η : ℝ := 1 / (5 * u)
  have hη_pos : 0 < η := by positivity
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hchar_rpow := sum_one_add_jacobi_div_rpow_le hp hq hp2 hq2 hpq hη_pos z0
  have hl_rpow_le : ∀ l ∈ Pz, (l : ℝ) ^ η ≤ 1001 / 1000 := by
    intro l hl
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Nat.mem_primesBelow.mp hl).2.pos
    have hl_le_z0 : (l : ℝ) ≤ Real.exp (u / (210 * t)) :=
      (by exact_mod_cast Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hl).1 : (l : ℝ) ≤ z0).trans hz0_le
    have h1 : (l : ℝ) ^ η ≤ (Real.exp (u / (210 * t))) ^ η :=
      Real.rpow_le_rpow hl_pos.le hl_le_z0 hη_pos.le
    rw [← Real.exp_mul] at h1
    have hexp_arg : u / (210 * t) * η ≤ 1 / 2000 := by
      dsimp only [η]
      have : u / (210 * t) * (1 / (5 * u)) = 1 / (1050 * t) := by
        field_simp [hu_pos.ne', ht_pos.ne']; ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [ht_ge]
    exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans exp_one_div_2000_le)
  have hQ_bound : Real.log ((1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ))) + 4 ≤ (1005 / 1000 : ℝ) * t := by
    have h1η : 1 + 1 / η ≤ 6 * u := by
      dsimp only [η]; field_simp [hu_pos.ne']; linarith only [hu_ge_1e15]
    have hQ_le : ((p * q : ℕ) : ℝ) ≤ 4 * u ^ 2 := by
      push_cast
      have h1 : (p : ℝ) ≤ 2 * u := by linarith only [hp_hi, hy_le_u]
      have h2 : (q : ℝ) ≤ 2 * u := by linarith only [hq_hi, hy_le_u]
      nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
    have hlogQ : Real.log ((p * q : ℕ) : ℝ) ≤ 2 * t + 2 := by
      have h1 := Real.log_le_log (by exact_mod_cast Nat.mul_pos hp.pos hq.pos) hQ_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hu_pos.ne'), Real.log_pow] at h1
      have h4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith only [Real.log_two_lt_d9]
      have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2cast] at h1
      change Real.log ((p * q : ℕ) : ℝ) ≤ 2 * Real.log u + 2
      linarith only [h1, h4]
    have hlogQ_nn : 0 ≤ Real.log ((p * q : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hp.pos hq.pos)
    have hprod_le : (1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ)) ≤ 18 * u * t := by
      have h2Q : 2 + Real.log ((p * q : ℕ) : ℝ) ≤ 3 * t := by linarith only [hlogQ, ht_ge]
      calc (1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ))
          ≤ (6 * u) * (3 * t) := mul_le_mul h1η h2Q (by linarith only [hlogQ_nn]) (by linarith only [hu_pos])
        _ = 18 * u * t := by ring
    have hlog_prod : Real.log ((1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ))) ≤
        Real.log 18 + t + Real.log t := by
      have hpos1 : 0 < (1 + 1 / η) * (2 + Real.log ((p * q : ℕ) : ℝ)) :=
        mul_pos (by linarith only [div_pos (by norm_num : (0 : ℝ) < 1) hη_pos]) (by linarith only [hlogQ_nn])
      have h1 := Real.log_le_log hpos1 hprod_le
      rw [Real.log_mul (mul_ne_zero (by norm_num) hu_pos.ne') ht_pos.ne',
          Real.log_mul (by norm_num) hu_pos.ne'] at h1
      exact h1
    have hlog18 : Real.log 18 ≤ 4 := by
      have h := Real.log_le_log (by norm_num) (show (18 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) by norm_num)
      rw [Real.log_pow] at h; norm_num at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [hlog_prod, hlog18, hlogt, ht_ge]
  have hsum_char_upper : ∑ l ∈ Pmid, (1 + (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) ≤
      (1007 / 1000 : ℝ) * t := by
    have hJ_ge : ∀ l : ℕ, 0 ≤ 1 + (J((l : ℤ) | (p * q)) : ℝ) := by
      intro l
      have : NeZero (p * q) := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
      rcases eq_or_ne (J((l : ℤ) | (p * q))) 0 with h0 | hne
      · simp [h0]
      · have hcop : ((l : ℤ).gcd (p * q)) = 1 := by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> norm_num [h1]
    calc ∑ l ∈ Pmid, (1 + (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ)
        ≤ ∑ l ∈ Pz, (1 + (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun l _ _ => div_nonneg (hJ_ge l) (Nat.cast_nonneg l))
      _ ≤ ∑ l ∈ Pz, (1001 / 1000 : ℝ) * ((1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η))) := by
            refine sum_le_sum fun l hl => ?_
            have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Nat.mem_primesBelow.mp hl).2.pos
            have hrew : (1 : ℝ) / (l : ℝ) = (l : ℝ) ^ η * (l : ℝ) ^ (-(1 + η)) := by
              rw [← Real.rpow_add hl_pos, show η + -(1 + η) = -1 by ring, Real.rpow_neg_one, one_div]
            have hnn : 0 ≤ (1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η)) :=
              mul_nonneg (hJ_ge l) (Real.rpow_nonneg hl_pos.le _)
            calc (1 + (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ)
                = (l : ℝ) ^ η * ((1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η))) := by
                    rw [div_eq_mul_one_div, hrew]; ring
              _ ≤ (1001 / 1000 : ℝ) * ((1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η))) :=
                    mul_le_mul_of_nonneg_right (hl_rpow_le l hl) hnn
      _ = (1001 / 1000 : ℝ) * ∑ l ∈ Pz, (1 + (J((l : ℤ) | (p * q)) : ℝ)) * (l : ℝ) ^ (-(1 + η)) := by
            rw [← Finset.mul_sum]
      _ ≤ (1001 / 1000 : ℝ) * ((1005 / 1000 : ℝ) * t) := by linarith only [hchar_rpow, hQ_bound]
      _ ≤ (1007 / 1000 : ℝ) * t := by linarith only [ht_pos]
  have hsum_neg : (973 / 1000 : ℝ) * t ≤ ∑ l ∈ Pmid, (1 - (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) := by
    have heq : ∑ l ∈ Pmid, (1 - (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) =
        2 * (∑ l ∈ Pmid, (1 : ℝ) / (l : ℝ)) -
        ∑ l ∈ Pmid, (1 + (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun l _ => by ring
    linarith only [heq, hsum_mid_ge, hsum_char_upper]
  set Lpm := Pmid.filter (fun l => J((-(p : ℤ)) | l) = 1 ∧ J((-(q : ℤ)) | l) = -1)
  set Lmp := Pmid.filter (fun l => J((-(q : ℤ)) | l) = 1 ∧ J((-(p : ℤ)) | l) = -1)
  have hmid_props : ∀ l ∈ Pmid, l.Prime ∧ 3 ≤ l ∧ L0 < l ∧ l ≤ z0 ∧ ¬ l ∣ p ∧ ¬ l ∣ q := by
    intro l hl
    obtain ⟨hlz, hlgt⟩ := mem_filter.mp hl
    obtain ⟨hllt, hlp⟩ := Nat.mem_primesBelow.mp hlz
    have hlgtR : (L0 : ℝ) < (l : ℝ) := by exact_mod_cast hlgt
    have hlp_gt : p < l := by exact_mod_cast (by linarith only [hp_hi, hL0_gt_2y, hlgtR] : (p : ℝ) < l)
    have hlq_gt : q < l := by exact_mod_cast (by linarith only [hq_hi, hL0_gt_2y, hlgtR] : (q : ℝ) < l)
    exact ⟨hlp, by omega, hlgt, Nat.lt_succ_iff.mp hllt,
      Nat.not_dvd_of_pos_of_lt hp.pos hlp_gt, Nat.not_dvd_of_pos_of_lt hq.pos hlq_gt⟩
  have hpart : ∑ l ∈ Pmid, (1 - (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) =
      (∑ l ∈ Lpm, (2 : ℝ) / (l : ℝ)) + (∑ l ∈ Lmp, (2 : ℝ) / (l : ℝ)) := by
    have hdisj : Disjoint Lpm Lmp := by
      rw [Finset.disjoint_left]; intro l h1 h2
      have ha := (mem_filter.mp h1).2.1; have hb := (mem_filter.mp h2).2.2; omega
    rw [← Finset.sum_union hdisj]
    have hsub : Lpm ∪ Lmp ⊆ Pmid := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ l ∈ Pmid \ (Lpm ∪ Lmp), (1 - (J((l : ℤ) | (p * q)) : ℝ)) / (l : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [mem_sdiff] at hl
      obtain ⟨hlp, hl3, _, _, hlndp, hlndq⟩ := hmid_props l hl.1
      have hqr := jacobiSym_neg_mul_eq hp4 hq4 (hlp.odd_of_ne_two (by omega))
      have hcop_p : ((-(p : ℤ)).gcd l) = 1 := by
        rw [Int.neg_gcd, Int.gcd_natCast_natCast]; exact (hlp.coprime_iff_not_dvd.mpr hlndp).symm
      have hcop_q : ((-(q : ℤ)).gcd l) = 1 := by
        rw [Int.neg_gcd, Int.gcd_natCast_natCast]; exact (hlp.coprime_iff_not_dvd.mpr hlndq).symm
      rcases jacobiSym.eq_one_or_neg_one hcop_p with hp1 | hp1 <;>
        rcases jacobiSym.eq_one_or_neg_one hcop_q with hq1 | hq1
      · rw [← hqr, hp1, hq1]; norm_num
      · exfalso; exact hl.2 (mem_union_left _ (mem_filter.mpr ⟨hl.1, hp1, hq1⟩))
      · exfalso; exact hl.2 (mem_union_right _ (mem_filter.mpr ⟨hl.1, hq1, hp1⟩))
      · rw [← hqr, hp1, hq1]; norm_num
    rw [hzero, zero_add]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨hlp, hl3, _, _, _, _⟩ := hmid_props l (hsub hl)
    have hqr := jacobiSym_neg_mul_eq hp4 hq4 (hlp.odd_of_ne_two (by omega))
    rcases mem_union.mp hl with h1 | h2
    · obtain ⟨_, hp1, hq1⟩ := mem_filter.mp h1; rw [← hqr, hp1, hq1]; norm_num
    · obtain ⟨_, hq1, hp1⟩ := mem_filter.mp h2; rw [← hqr, hp1, hq1]; norm_num
  have hgS_upper : ∀ L ⊆ Pmid,
      ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ≤ (425 / 100 : ℝ) * t := by
    intro L hLP
    have hterm : ∀ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ≤ (21 / 10 : ℝ) * ((1 : ℝ) / (l : ℝ)) := by
      intro l hl
      obtain ⟨_, _, hlgt, _, _, _⟩ := hmid_props l (hLP hl)
      have hl100 : (100 : ℝ) ≤ l := by exact_mod_cast (by omega : 100 ≤ l)
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith only [hl100]) (by linarith only [hl100])]
      nlinarith only [hl100]
    have hsum_inv : ∑ l ∈ L, (1 : ℝ) / (l : ℝ) ≤ (201 / 100 : ℝ) * t := by
      calc ∑ l ∈ L, (1 : ℝ) / (l : ℝ)
          ≤ ∑ l ∈ Pz, (1 : ℝ) / (l : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (hLP.trans (Finset.filter_subset _ _))
                (fun _ _ _ => by positivity)
        _ ≤ 2 * Real.log (Real.log (z0 : ℝ)) + 8 := mertens_upper z0 (by omega)
        _ ≤ (201 / 100 : ℝ) * t := by linarith only [hloglogz0_le, ht_ge]
    calc ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2)
        ≤ ∑ l ∈ L, (21 / 10 : ℝ) * ((1 : ℝ) / (l : ℝ)) := sum_le_sum hterm
      _ = (21 / 10 : ℝ) * ∑ l ∈ L, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (21 / 10 : ℝ) * ((201 / 100 : ℝ) * t) := by linarith only [hsum_inv]
      _ ≤ (425 / 100 : ℝ) * t := by linarith only [ht_pos]
  have hgS_ge_two_div : ∀ L ⊆ Pmid,
      ∑ l ∈ L, (2 : ℝ) / (l : ℝ) ≤ ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) := by
    intro L hLP
    refine sum_le_sum fun l hl => ?_
    obtain ⟨_, hl3, _, _, _, _⟩ := hmid_props l (hLP hl)
    have hlR : (3 : ℝ) ≤ l := by exact_mod_cast hl3
    rw [div_le_div_iff₀ (by linarith only [hlR]) (by nlinarith only [hlR])]
    nlinarith only [hlR]
  by_cases hwin : (485 / 1000 : ℝ) * t ≤ ∑ l ∈ Lpm, (2 : ℝ) / (l : ℝ)
  · refine ⟨Lpm, fun l hl => ?_, Or.inl fun l hl => ?_,
      hwin.trans (hgS_ge_two_div Lpm (Finset.filter_subset _ _)),
      hgS_upper Lpm (Finset.filter_subset _ _)⟩
    · obtain ⟨h1, h2, h3, h4, _, _⟩ := hmid_props l (Finset.filter_subset _ _ hl); exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨_, _, _, _, h5, h6⟩ := hmid_props l (Finset.filter_subset _ _ hl)
      exact ⟨h5, h6, (mem_filter.mp hl).2.1, (mem_filter.mp hl).2.2⟩
  · have hwin2 : (485 / 1000 : ℝ) * t ≤ ∑ l ∈ Lmp, (2 : ℝ) / (l : ℝ) := by
      linarith only [hwin, hsum_neg, hpart, ht_pos]
    refine ⟨Lmp, fun l hl => ?_, Or.inr fun l hl => ?_,
      hwin2.trans (hgS_ge_two_div Lmp (Finset.filter_subset _ _)),
      hgS_upper Lmp (Finset.filter_subset _ _)⟩
    · obtain ⟨h1, h2, h3, h4, _, _⟩ := hmid_props l (Finset.filter_subset _ _ hl); exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨_, _, _, _, h5, h6⟩ := hmid_props l (Finset.filter_subset _ _ hl)
      exact ⟨h6, h5, (mem_filter.mp hl).2.1, (mem_filter.mp hl).2.2⟩

/-- Lower bound `u ^ 0.48 ≤ SD = ∑_{e ∈ U} gS e` via the Chernoff tail truncation. -/
lemma selberg_SD_lower_bound {x : ℝ} (hx : Real.exp (Real.exp 20000) ≤ x)
    {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ Nat.floor (Real.log x ^ 2) < l ∧
      l ≤ Nat.floor (Real.exp (Real.log x / (210 * Real.log (Real.log x)))))
    (hSL_lo : (485 / 1000 : ℝ) * Real.log (Real.log x) ≤
      ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2))
    (hSL_hi : ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ≤
      (425 / 100 : ℝ) * Real.log (Real.log x)) :
    let u := Real.log x
    let D := Nat.floor (Real.exp (u / 20))
    let U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
    u ^ ((48 : ℝ) / 100) ≤ ∑ e ∈ U, gS e := by
  intro u D U
  set t := Real.log u
  set L0 := Nat.floor (u ^ 2)
  set z0 := Nat.floor (Real.exp (u / (210 * t)))
  set M := Nat.floor (10 * t)
  obtain ⟨_, _, hu_pos, ht_ge, hu_ge_1e15, _, _, _⟩ := basic_scale_bounds hx
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hL0_ge : 100 ≤ L0 := by
    rw [Nat.le_floor_iff (by positivity)]; push_cast; nlinarith only [hu_ge_1e15]
  have hz0_ge : 1 ≤ z0 := by
    rw [Nat.le_floor_iff (Real.exp_nonneg _), Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hz0_le : (z0 : ℝ) ≤ Real.exp (u / (210 * t)) := Nat.floor_le (Real.exp_nonneg _)
  have hzMD : z0 ^ M ≤ D := by
    have hreal : ((z0 ^ M : ℕ) : ℝ) ≤ Real.exp (u / 20) - 1 := by
      rw [Nat.cast_pow]
      have h1 : (z0 : ℝ) ^ M ≤ (Real.exp (u / (210 * t))) ^ M :=
        pow_le_pow_left₀ (Nat.cast_nonneg z0) hz0_le M
      rw [← Real.exp_nat_mul] at h1
      have hM_le : (M : ℝ) ≤ 10 * t := Nat.floor_le (by positivity)
      have harg : (M : ℝ) * (u / (210 * t)) ≤ u / 21 := by
        have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ u / (210 * t))
        have heq : (10 * t) * (u / (210 * t)) = u / 21 := by field_simp [ht_pos.ne']; ring
        linarith only [this, heq]
      have hratio : Real.exp (u / 20) = Real.exp (u / 21) * Real.exp (u / 420) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : 2 ≤ Real.exp (u / 420) := by
        linarith only [Real.add_one_le_exp (u / 420), hu_ge_1e15]
      have h4 : 1 ≤ Real.exp (u / 21) := Real.one_le_exp (by positivity)
      have h2 : Real.exp (u / 21) + 1 ≤ Real.exp (u / 20) := by nlinarith only [hratio, h3, h4]
      exact h1.trans ((Real.exp_le_exp.mpr harg).trans (by linarith only [h2]))
    have hfl := Nat.sub_one_lt_floor (Real.exp (u / 20))
    have hlt : ((z0 ^ M : ℕ) : ℝ) < (D : ℝ) + 1 := by linarith only [hreal, hfl]
    have hnat : z0 ^ M < D + 1 := by exact_mod_cast hlt
    omega
  let φ : ℕ → ℝ := fun l => (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2)
  have hch := selberg_SD_chernoff_lower (fun l hl => ⟨(hL l hl).1, (hL l hl).2.1⟩)
    hz0_ge (fun l hl => (hL l hl).2.2.2) hzMD
  change (∏ l ∈ L, (1 + φ l)) - ((1 : ℝ) / 2) ^ M * (∏ l ∈ L, (1 + 2 * φ l)) ≤ ∑ e ∈ U, gS e at hch
  have hφ_nn : ∀ l ∈ L, 0 ≤ φ l := by
    intro l hl; dsimp only [φ]
    have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast (hL l hl).2.1
    have : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith only [hl3]
    positivity
  have hφ_le3 : ∀ l ∈ L, φ l ≤ 3 / (l : ℝ) := by
    intro l hl; dsimp only [φ]
    have hl100 : (100 : ℝ) ≤ l := by
      have := (hL l hl).2.2.1; exact_mod_cast (by omega : 100 ≤ l)
    rw [div_le_div_iff₀ (by nlinarith only [hl100]) (by linarith only [hl100])]
    nlinarith only [hl100]
  have hprod_lo : Real.exp ((∑ l ∈ L, φ l) - 1) ≤ ∏ l ∈ L, (1 + φ l) := by
    rw [← Real.exp_log (Finset.prod_pos fun l hl => by linarith only [hφ_nn l hl]), Real.exp_le_exp]
    rw [Real.log_prod fun l hl => by linarith only [hφ_nn l hl]]
    have h1 : ∑ l ∈ L, (φ l - (φ l) ^ 2) ≤ ∑ l ∈ L, Real.log (1 + φ l) :=
      sum_le_sum fun l hl => sub_sq_le_log_one_add (hφ_nn l hl)
    rw [sum_sub_distrib] at h1
    have hsq : ∑ l ∈ L, (φ l) ^ 2 ≤ 1 := by
      calc ∑ l ∈ L, (φ l) ^ 2
          ≤ ∑ l ∈ L, 9 * ((1 : ℝ) / ((l : ℝ) ^ 2)) := by
              refine sum_le_sum fun l hl => ?_
              have hsq1 := sq_le_sq' (by linarith only [hφ_nn l hl, hφ_le3 l hl]) (hφ_le3 l hl)
              calc (φ l) ^ 2 ≤ (3 / (l : ℝ)) ^ 2 := hsq1
                _ = 9 * ((1 : ℝ) / ((l : ℝ) ^ 2)) := by ring
        _ = 9 * ∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ 9 * ∑ g ∈ Icc (L0 + 1) z0, (1 : ℝ) / ((g : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro l hl
              exact mem_Icc.mpr ⟨by have := (hL l hl).2.2.1; omega, (hL l hl).2.2.2⟩
        _ ≤ 9 * (1 / (L0 : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L0 z0 (by omega)) (by norm_num)
        _ ≤ 1 := by
              have hL0R : (100 : ℝ) ≤ L0 := by exact_mod_cast hL0_ge
              rw [mul_one_div, div_le_one (by linarith only [hL0R])]; linarith only [hL0R]
    linarith only [h1, hsq]
  have hprod_hi : ((1 : ℝ) / 2) ^ M * (∏ l ∈ L, (1 + 2 * φ l)) ≤
      Real.exp (2 * (∑ l ∈ L, φ l) - (M : ℝ) * Real.log 2) := by
    have h1 : ∏ l ∈ L, (1 + 2 * φ l) ≤ ∏ l ∈ L, Real.exp (2 * φ l) :=
      Finset.prod_le_prod (fun l hl => by linarith only [hφ_nn l hl])
        (fun l _ => by linarith only [Real.add_one_le_exp (2 * φ l)])
    rw [← Real.exp_sum, ← Finset.mul_sum] at h1
    have hpow2 : ((1 : ℝ) / 2) ^ M = Real.exp (-((M : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    rw [hpow2, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (2 * _))]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
  have hM_lo : (10 : ℝ) * t - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor (10 * t)).le
  have hhalf_eq : (1 / 2 : ℝ) * Real.exp ((∑ l ∈ L, φ l) - 1) =
      Real.exp ((∑ l ∈ L, φ l) - 1 - Real.log 2) := by
    conv_rhs => rw [Real.exp_sub, Real.exp_log (by norm_num)]
    ring
  have htail_half : Real.exp (2 * (∑ l ∈ L, φ l) - (M : ℝ) * Real.log 2) ≤
      (1 / 2 : ℝ) * Real.exp ((∑ l ∈ L, φ l) - 1) := by
    rw [hhalf_eq, Real.exp_le_exp]
    have hlog2_gt := Real.log_two_gt_d9
    have hlog2_lt := Real.log_two_lt_d9
    have hMlog : (69 / 10 : ℝ) * t - 1 ≤ (M : ℝ) * Real.log 2 := by
      nlinarith only [hM_lo, hlog2_gt, ht_ge]
    have hSL_hi' : ∑ l ∈ L, φ l ≤ (425 / 100 : ℝ) * t := hSL_hi
    linarith only [hSL_hi', hMlog, ht_ge, hlog2_lt]
  have hexp_u48 : u ^ ((48 : ℝ) / 100) ≤ (1 / 2 : ℝ) * Real.exp ((∑ l ∈ L, φ l) - 1) := by
    rw [Real.rpow_def_of_pos hu_pos, hhalf_eq, Real.exp_le_exp]
    have hlog2 := Real.log_two_lt_d9
    have hSL_lo' : (485 / 1000 : ℝ) * t ≤ ∑ l ∈ L, φ l := hSL_lo
    change t * (48 / 100 : ℝ) ≤ (∑ l ∈ L, φ l) - 1 - Real.log 2
    linarith only [hSL_lo', hlog2, ht_ge]
  linarith only [hch, hprod_lo, hprod_hi, htail_half, hexp_u48]

/-- Oriented uniform intersection bound when `L` splits in `Q(√-p)` and stays inert in `Q(√-q)`. -/
lemma oriented_pair_inter_bound {x : ℝ} (hx : Real.exp (Real.exp 20000) ≤ x)
    {p q : ℕ} (hp : p.Prime)
    (hp_lo : Real.log x ^ betaConst ≤ (p : ℝ))
    {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ Nat.floor (Real.log x ^ 2) < l ∧
      l ≤ Nat.floor (Real.exp (Real.log x / (210 * Real.log (Real.log x)))) ∧
      ¬ l ∣ p ∧ ¬ l ∣ q ∧ J((-(p : ℤ)) | l) = 1 ∧ J((-(q : ℤ)) | l) = -1)
    (hSL_lo : (485 / 1000 : ℝ) * Real.log (Real.log x) ≤
      ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2))
    (hSL_hi : ∑ l ∈ L, (2 * (l : ℝ) - 1) / (((l : ℝ) - 1) ^ 2) ≤
      (425 / 100 : ℝ) * Real.log (Real.log x)) :
    let y := Real.log x ^ betaConst
    let S (r : ℕ) := (Icc 1 (Nat.floor x)).filter fun n =>
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + r ^ 3 * v ^ 2
    (((S p ∩ S q).card : ℝ)) ≤
      6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100)) := by
  intro y S
  set u := Real.log x
  set t := Real.log u
  set L0 := Nat.floor (u ^ 2)
  set z0 := Nat.floor (Real.exp (u / (210 * t)))
  set D := Nat.floor (Real.exp (u / 20))
  obtain ⟨hx_pos, hx_ge1, hu_pos, ht_ge, hu_ge_1e15, _, hy_le_u, _⟩ := basic_scale_bounds hx
  change 0 < u at hu_pos
  change 20000 ≤ t at ht_ge
  change (10 ^ 15 : ℝ) ≤ u at hu_ge_1e15
  change y ≤ u at hy_le_u
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hu_pos _
  have hp32_ge : y ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hy_pos.le hp_lo (by norm_num)
  have hL0_ge : 100 ≤ L0 := by
    rw [Nat.le_floor_iff (by positivity)]; push_cast; nlinarith only [hu_ge_1e15]
  have hL0_lo : u ^ 2 / 2 ≤ (L0 : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (u ^ 2); nlinarith only [hu_ge_1e15, hfl]
  have hL0_le : (L0 : ℝ) ≤ u ^ 2 := Nat.floor_le (by positivity)
  have hz0_le : (z0 : ℝ) ≤ Real.exp (u / (210 * t)) := Nat.floor_le (Real.exp_nonneg _)
  have hD_ge : 1 ≤ D := by
    rw [Nat.le_floor_iff (Real.exp_nonneg _), Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hD_le : (D : ℝ) ≤ Real.exp (u / 20) := Nat.floor_le (Real.exp_nonneg _)
  set U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ L)
  set SD : ℝ := ∑ e ∈ U, gS e
  have hSD_ge : u ^ ((48 : ℝ) / 100) ≤ SD :=
    selberg_SD_lower_bound hx (fun l hl => ⟨(hL l hl).1, (hL l hl).2.1, (hL l hl).2.2.1, (hL l hl).2.2.2.1⟩)
      hSL_lo hSL_hi
  have h3way := pair_inter_three_way_bound hx_ge1 hp.pos (by omega : 1 ≤ L0)
    (fun l hl => ⟨(hL l hl).1, (hL l hl).2.1, (hL l hl).2.2.1, (hL l hl).2.2.2.2.1,
      (hL l hl).2.2.2.2.2.1, (hL l hl).2.2.2.2.2.2.2⟩)
  dsimp only at h3way
  set Ag := fun g : ℕ => Nat.floor (Real.sqrt x / (g : ℝ))
  set Bg := fun g : ℕ => Nat.floor (Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ))
  have hprod_sqrt : Real.sqrt x * Real.sqrt (x / ((p : ℝ) ^ 3)) = x / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [Real.sqrt_div hx_pos.le, ← mul_div_assoc, Real.mul_self_sqrt hx_pos.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have hsum_AgBg : ∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ)) ≤ 2 * (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) := by
    have hAgBg : ∀ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ)) ≤
        (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
      intro g hg
      have hgpos : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
      have hA : (Ag g : ℝ) ≤ Real.sqrt x / (g : ℝ) := Nat.floor_le (by positivity)
      have hB : (Bg g : ℝ) ≤ Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ) := Nat.floor_le (by positivity)
      calc (Ag g : ℝ) * (Bg g : ℝ)
          ≤ (Real.sqrt x / (g : ℝ)) * (Real.sqrt (x / ((p : ℝ) ^ 3)) / (g : ℝ)) :=
              mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
        _ = (Real.sqrt x * Real.sqrt (x / ((p : ℝ) ^ 3))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by ring
        _ = (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by rw [hprod_sqrt]
    calc ∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))
        ≤ ∑ g ∈ Icc 1 L0, (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := sum_le_sum hAgBg
      _ = (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * ∑ g ∈ Icc 1 L0, (1 : ℝ) / ((g : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_from_one_le_two L0) (by positivity)
      _ = 2 * (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) := by ring
  have hxp_le_xy : x / ((p : ℝ) ^ ((3 : ℝ) / 2)) ≤ x / (y ^ ((3 : ℝ) / 2)) :=
    div_le_div_of_nonneg_left hx_pos.le (by positivity) hp32_ge
  have hu48_le : u ^ ((48 : ℝ) / 100) ≤ u := by
    conv_rhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge_1e15]) (by norm_num)
  have hu48_le_L0 : 10 * u ^ ((48 : ℝ) / 100) ≤ (L0 : ℝ) := by
    nlinarith only [hu48_le, hL0_lo, hu_ge_1e15]
  have hPiece1 : (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * (1 / (L0 : ℝ)) ≤
      x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
    have hinv : 1 / (L0 : ℝ) ≤ 1 / u ^ ((48 : ℝ) / 100) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu_pos _) (by linarith only [hu48_le_L0, Real.rpow_pos_of_pos hu_pos ((48 : ℝ) / 100)])
    calc (x / ((p : ℝ) ^ ((3 : ℝ) / 2))) * (1 / (L0 : ℝ))
        ≤ (x / (y ^ ((3 : ℝ) / 2))) * (1 / u ^ ((48 : ℝ) / 100)) :=
            mul_le_mul hxp_le_xy hinv (by positivity) (by positivity)
      _ = x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by ring
  have hsmall_exp : (10 : ℝ) * u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) ≤
      x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
    rw [le_div_iff₀ (by positivity)]
    have hy32 : y ^ ((3 : ℝ) / 2) ≤ u ^ 2 := by
      calc y ^ ((3 : ℝ) / 2) ≤ u ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow hy_pos.le hy_le_u (by norm_num)
        _ ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge_1e15]) (by norm_num)
        _ = u ^ 2 := Real.rpow_two u
    have hpoly : (10 : ℝ) * u ^ 2 * (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) ≤ Real.exp ((19 : ℝ) / 100 * u) := by
      have h1 : (10 : ℝ) * u ^ 2 * (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) ≤ 10 * u ^ 5 := by
        have hmul := mul_le_mul hy32 hu48_le (Real.rpow_nonneg hu_pos.le _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 10 * u ^ 2)
        have heq : (10 : ℝ) * u ^ 2 * (u ^ 2 * u) = 10 * u ^ 5 := by ring
        linarith only [h2, heq]
      have h2 : (10 : ℝ) * u ^ 5 ≤ Real.exp ((19 : ℝ) / 100 * u) := by
        have h7 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (19 : ℝ) / 100 * u) 7
        simp [Finset.sum_range_succ, Nat.factorial] at h7
        have hnn : (0 : ℝ) ≤ 1 + 19 / 100 * u + (19 / 100 * u) ^ 2 / 2 +
            (19 / 100 * u) ^ 3 / 6 + (19 / 100 * u) ^ 4 / 24 + (19 / 100 * u) ^ 5 / 120 := by positivity
        have hc : (10 : ℝ) ≤ (19 / 100 : ℝ) ^ 6 / 720 * u := by linarith only [hu_ge_1e15]
        have h6 : (10 : ℝ) * u ^ 5 ≤ ((19 : ℝ) / 100 * u) ^ 6 / 720 := by
          have heq : ((19 : ℝ) / 100 * u) ^ 6 / 720 = ((19 / 100 : ℝ) ^ 6 / 720 * u) * u ^ 5 := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hc (by positivity)
        linarith only [h7, hnn, h6]
      linarith only [h1, h2]
    calc (10 : ℝ) * u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) * (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))
        = ((10 : ℝ) * u ^ 2 * (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) * Real.exp ((81 : ℝ) / 100 * u) := by ring
      _ ≤ Real.exp ((19 : ℝ) / 100 * u) * Real.exp ((81 : ℝ) / 100 * u) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      _ = x := Real.exp_log hx_pos
  have hsqrt_eq : Real.sqrt x = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [u]; ring
  have hPiece2 : ∑ g ∈ Icc 1 L0, ∑ l ∈ L, (2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1)) ≤
      2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
    have hsplit : ∑ g ∈ Icc 1 L0, ∑ l ∈ L, (2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1)) =
        2 * (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) * (∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2)) +
        2 * (L.card : ℝ) * (∑ g ∈ Icc 1 L0, (Bg g : ℝ)) := by
      have h1 : ∀ g ∈ Icc 1 L0,
          ∑ l ∈ L, (2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1)) =
          2 * ((Ag g : ℝ) * (Bg g : ℝ)) * (∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2)) +
          2 * (L.card : ℝ) * (Bg g : ℝ) := by
        intro g _
        have hrew : ∀ l ∈ L, 2 * ((Bg g : ℝ)) * (((Ag g : ℝ)) / ((l : ℝ) ^ 2) + 1) =
            (2 * ((Ag g : ℝ) * (Bg g : ℝ))) * ((1 : ℝ) / ((l : ℝ) ^ 2)) + 2 * (Bg g : ℝ) := fun l _ => by ring
        rw [sum_congr rfl hrew, sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      rw [sum_congr rfl h1, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit]
    have hL_inv2 : ∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2) ≤ 1 / (L0 : ℝ) := by
      calc ∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2)
          ≤ ∑ g ∈ Icc (L0 + 1) z0, (1 : ℝ) / ((g : ℝ) ^ 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro l hl; exact mem_Icc.mpr ⟨by have := (hL l hl).2.2.1; omega, (hL l hl).2.2.2.1⟩
        _ ≤ 1 / (L0 : ℝ) := sum_inv_sq_tail_le L0 z0 (by omega)
    have hP2a : 2 * (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) * (∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2)) ≤
        x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
      have hA : 2 * (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) ≤ 4 * (x / (y ^ ((3 : ℝ) / 2))) := by
        linarith only [hsum_AgBg, hxp_le_xy]
      have h1 := mul_le_mul hA hL_inv2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hinv : 4 * (1 / (L0 : ℝ)) ≤ 1 / u ^ ((48 : ℝ) / 100) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu_pos _)]
        linarith only [hu48_le_L0, Real.rpow_pos_of_pos hu_pos ((48 : ℝ) / 100)]
      calc 2 * (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) * (∑ l ∈ L, (1 : ℝ) / ((l : ℝ) ^ 2))
          ≤ (x / (y ^ ((3 : ℝ) / 2))) * (4 * (1 / (L0 : ℝ))) := by linarith only [h1]
        _ ≤ (x / (y ^ ((3 : ℝ) / 2))) * (1 / u ^ ((48 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by ring
    have hL_card : (L.card : ℝ) ≤ Real.exp (u / (210 * t)) := by
      have hsub : L ⊆ Icc 1 z0 := fun l hl => mem_Icc.mpr ⟨(hL l hl).1.pos, (hL l hl).2.2.2.1⟩
      have hle : L.card ≤ z0 := by have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      exact (by exact_mod_cast hle : (L.card : ℝ) ≤ z0).trans hz0_le
    have hsum_Bg : ∑ g ∈ Icc 1 L0, (Bg g : ℝ) ≤ (L0 : ℝ) * Real.sqrt x := by
      calc ∑ g ∈ Icc 1 L0, (Bg g : ℝ)
          ≤ ∑ _g ∈ Icc 1 L0, Real.sqrt x := by
              refine sum_le_sum fun g hg => ?_
              have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hg).1
              have hp3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast (one_le_pow₀ hp.pos)
              exact (Nat.floor_le (by positivity)).trans
                ((div_le_self (Real.sqrt_nonneg _) hg1).trans (Real.sqrt_le_sqrt (div_le_self hx_pos.le hp3)))
        _ = (L0 : ℝ) * Real.sqrt x := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have hP2b : 2 * (L.card : ℝ) * (∑ g ∈ Icc 1 L0, (Bg g : ℝ)) ≤
        x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
      have hexp_mul : Real.exp (u / (210 * t)) * Real.sqrt x ≤ Real.exp ((81 : ℝ) / 100 * u) := by
        rw [hsqrt_eq, ← Real.exp_add, Real.exp_le_exp]
        have : u / (210 * t) ≤ u / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact mul_le_mul_of_nonneg_left (by linarith only [ht_ge]) hu_pos.le
        linarith only [this, hu_pos]
      have hmul1 : (L.card : ℝ) * (∑ g ∈ Icc 1 L0, (Bg g : ℝ)) ≤
          Real.exp (u / (210 * t)) * ((L0 : ℝ) * Real.sqrt x) :=
        mul_le_mul hL_card hsum_Bg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Real.exp_nonneg _)
      have hmul2 : (L0 : ℝ) * (Real.exp (u / (210 * t)) * Real.sqrt x) ≤
          u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) :=
        mul_le_mul hL0_le hexp_mul (by positivity) (by positivity)
      have hcomm : Real.exp (u / (210 * t)) * ((L0 : ℝ) * Real.sqrt x) =
          (L0 : ℝ) * (Real.exp (u / (210 * t)) * Real.sqrt x) := by ring
      have hpos_e : (0 : ℝ) ≤ u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) := by positivity
      linarith only [hmul1, hmul2, hcomm, hsmall_exp, hpos_e]
    have h2e : 2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
        2 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
    linarith only [hP2a, hP2b, h2e]
  have hPiece3 : ∑ g ∈ Icc 1 L0, (((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
        (fun ab => ∀ l ∈ L, ¬ l ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) ≤
      3 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
    have hL_sieve : ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ ¬ l ∣ p ∧ J((-(p : ℤ)) | l) = 1 :=
      fun l hl => ⟨(hL l hl).1, (hL l hl).2.1, (hL l hl).2.2.2.2.1, (hL l hl).2.2.2.2.2.2.1⟩
    have h1 : ∑ g ∈ Icc 1 L0, (((Icc 1 (Ag g) ×ˢ Icc 1 (Bg g)).filter
          (fun ab => ∀ l ∈ L, ¬ l ∣ ab.1 ^ 2 + p ^ 3 * ab.2 ^ 2)).card : ℝ) ≤
        (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) / SD +
        ∑ g ∈ Icc 1 L0, ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((Ag g : ℝ) + (Bg g : ℝ) + 1) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine sum_le_sum fun g _ => rect_sifted_upper hL_sieve hD_ge
    have hmain : (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) / SD ≤
        2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
      calc (∑ g ∈ Icc 1 L0, ((Ag g : ℝ) * (Bg g : ℝ))) / SD
          ≤ (2 * (x / (y ^ ((3 : ℝ) / 2)))) / u ^ ((48 : ℝ) / 100) :=
              div_le_div₀ (by positivity) (by linarith only [hsum_AgBg, hxp_le_xy])
                (Real.rpow_pos_of_pos hu_pos _) hSD_ge
        _ = 2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by ring
    have herr : ∑ g ∈ Icc 1 L0, ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((Ag g : ℝ) + (Bg g : ℝ) + 1) ≤
        x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := by
      have hD6 : ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) ≤ Real.exp ((3 : ℝ) / 10 * u) := by
        have hpow : (D : ℝ) ^ 6 ≤ (Real.exp (u / 20)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 6
        rw [← Real.exp_nat_mul] at hpow
        have heq1 : ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) = (D : ℝ) ^ 6 := by ring
        have heq2 : ((6 : ℕ) : ℝ) * (u / 20) = (3 : ℝ) / 10 * u := by norm_num; ring
        rw [heq1, ← heq2]; exact hpow
      have hterm : ∀ g ∈ Icc 1 L0,
          ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((Ag g : ℝ) + (Bg g : ℝ) + 1) ≤
          3 * Real.exp ((81 : ℝ) / 100 * u) := by
        intro g hg
        have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hg).1
        have hp3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast (one_le_pow₀ hp.pos)
        have hA : (Ag g : ℝ) ≤ Real.sqrt x :=
          (Nat.floor_le (by positivity)).trans (div_le_self (Real.sqrt_nonneg _) hg1)
        have hB : (Bg g : ℝ) ≤ Real.sqrt x :=
          (Nat.floor_le (by positivity)).trans
            ((div_le_self (Real.sqrt_nonneg _) hg1).trans (Real.sqrt_le_sqrt (div_le_self hx_pos.le hp3)))
        have h1le : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx_ge1
        have hAB1 : (Ag g : ℝ) + (Bg g : ℝ) + 1 ≤ 3 * Real.exp (u / 2) := by
          rw [← hsqrt_eq]; linarith only [hA, hB, h1le]
        calc ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((Ag g : ℝ) + (Bg g : ℝ) + 1)
            ≤ Real.exp ((3 : ℝ) / 10 * u) * (3 * Real.exp (u / 2)) :=
                mul_le_mul hD6 hAB1 (by positivity) (Real.exp_nonneg _)
          _ = 3 * Real.exp ((8 : ℝ) / 10 * u) := by
                rw [← mul_assoc, mul_comm _ 3, mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 3 * Real.exp ((81 : ℝ) / 100 * u) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu_pos])) (by norm_num)
      calc ∑ g ∈ Icc 1 L0, ((D : ℝ) ^ 2) * ((D : ℝ) ^ 4) * ((Ag g : ℝ) + (Bg g : ℝ) + 1)
          ≤ ∑ _g ∈ Icc 1 L0, (3 * Real.exp ((81 : ℝ) / 100 * u)) := sum_le_sum hterm
        _ = (L0 : ℝ) * (3 * Real.exp ((81 : ℝ) / 100 * u)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ u ^ 2 * (3 * Real.exp ((81 : ℝ) / 100 * u)) :=
              mul_le_mul_of_nonneg_right hL0_le (by positivity)
        _ ≤ 10 * u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) := by
              have hpos_e : (0 : ℝ) ≤ u ^ 2 * Real.exp ((81 : ℝ) / 100 * u) := by positivity
              linarith only [hpos_e]
        _ ≤ x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) := hsmall_exp
    have h2e : 2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
        2 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
    have h3e : 3 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
        3 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
    linarith only [h1, hmain, herr, h2e, h3e]
  have h2e : 2 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
      2 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
  have h3e : 3 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
      3 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
  have h6e : 6 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100)) =
      6 * (x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))) := by ring
  change (((S p ∩ S q).card : ℝ)) ≤ 6 * x / (y ^ ((3 : ℝ) / 2) * u ^ ((48 : ℝ) / 100))
  linarith only [h3way, hPiece1, hPiece2, hPiece3, h2e, h3e, h6e]

end E1081Part4

theorem OMA.solution : OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1.H2
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp (Real.exp 20000), fun x hx => ?_⟩
  intro y S P hP
  obtain ⟨hx_pos, _, hu_pos, ht_ge, _, _, _, _⟩ := E1081Part4.basic_scale_bounds hx
  have hy_eq : y = Real.log x ^ E1081Part4.betaConst := rfl
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hu_pos _
  have hpair : ∀ p ∈ P, ∀ q ∈ P.erase p,
      (((S p ∩ S q).card : ℝ)) ≤
        6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100)) := by
    intro p hp q hq
    have hq_mem : q ∈ P := Finset.mem_of_mem_erase hq
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    obtain ⟨hpp, hp4, hp_lo, hp_hi⟩ := hP p hp
    obtain ⟨hqp, hq4, hq_lo, hq_hi⟩ := hP q hq_mem
    obtain ⟨L, hL1, hL_or, hSL_lo, hSL_hi⟩ :=
      E1081Part4.exists_good_sifting_primes hx hpp hqp hp4 hq4 hpq hp_hi hq_hi
    rcases hL_or with hLpm | hLmp
    · exact E1081Part4.oriented_pair_inter_bound hx hpp hp_lo
        (fun l hl => ⟨(hL1 l hl).1, (hL1 l hl).2.1, (hL1 l hl).2.2.1, (hL1 l hl).2.2.2,
          (hLpm l hl).1, (hLpm l hl).2.1, (hLpm l hl).2.2.1, (hLpm l hl).2.2.2⟩)
        hSL_lo hSL_hi
    · rw [Finset.inter_comm]
      exact E1081Part4.oriented_pair_inter_bound hx hqp hq_lo
        (fun l hl => ⟨(hL1 l hl).1, (hL1 l hl).2.1, (hL1 l hl).2.2.1, (hL1 l hl).2.2.2,
          (hLmp l hl).1, (hLmp l hl).2.1, (hLmp l hl).2.2.1, (hLmp l hl).2.2.2⟩)
        hSL_lo hSL_hi
  have hP_card : (P.card : ℝ) ≤ 2 * y := by
    have hsub : P ⊆ Finset.Icc 1 (Nat.floor (2 * y)) := by
      intro p hp
      obtain ⟨hpp, _, _, hp_hi⟩ := hP p hp
      exact Finset.mem_Icc.mpr ⟨hpp.pos, (Nat.le_floor_iff (by positivity)).mpr hp_hi⟩
    have hle : P.card ≤ Nat.floor (2 * y) := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    exact (by exact_mod_cast hle : (P.card : ℝ) ≤ Nat.floor (2 * y)).trans (Nat.floor_le (by positivity))
  have hsum_le : (∑ p ∈ P, ∑ q ∈ P.erase p, (((S p ∩ S q).card : ℝ))) ≤
      (2 * y) ^ 2 * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) := by
    calc ∑ p ∈ P, ∑ q ∈ P.erase p, (((S p ∩ S q).card : ℝ))
        ≤ ∑ p ∈ P, ∑ _q ∈ P.erase p, (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
      _ ≤ ∑ _p ∈ P, (P.card : ℝ) * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.erase_subset p P)
      _ = (P.card : ℝ) ^ 2 * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * y) ^ 2 * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 2
  have hfinal : (2 * y) ^ 2 * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) ≤
      x / Real.log x ^ (Erdos1081.alpha + 1 / 100) := by
    have hy_cancel : y ^ 2 / y ^ ((3 : ℝ) / 2) = y ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_two y, ← Real.rpow_sub hy_pos]; norm_num
    have hrew : (2 * y) ^ 2 * (6 * x / (y ^ ((3 : ℝ) / 2) * Real.log x ^ ((48 : ℝ) / 100))) =
        (24 * x) / (Real.log x ^ ((48 : ℝ) / 100 - E1081Part4.betaConst / 2)) := by
      have hy_rpow : y ^ ((1 : ℝ) / 2) = Real.log x ^ (E1081Part4.betaConst / 2) := by
        rw [hy_eq, ← Real.rpow_mul hu_pos.le]; congr 1; ring
      have hdiv : Real.log x ^ ((48 : ℝ) / 100 - E1081Part4.betaConst / 2) =
          Real.log x ^ ((48 : ℝ) / 100) / Real.log x ^ (E1081Part4.betaConst / 2) :=
        Real.rpow_sub hu_pos _ _
      rw [hdiv, ← hy_rpow, ← hy_cancel]
      have hy32_ne : y ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      have hu48_ne : Real.log x ^ ((48 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
      field_simp [hy32_ne, hu48_ne]; ring
    rw [hrew, div_le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hu_pos _)]
    have hbeta := E1081Part4.betaConst_bounds
    have halpha := E1081Part4.alpha_plus_bound
    have hgap : (7 / 100 : ℝ) ≤ ((48 : ℝ) / 100 - E1081Part4.betaConst / 2) - (Erdos1081.alpha + 1 / 100) := by
      linarith only [hbeta.2, halpha]
    have h24 : (24 : ℝ) ≤ Real.log x ^ (((48 : ℝ) / 100 - E1081Part4.betaConst / 2) - (Erdos1081.alpha + 1 / 100)) := by
      have hu1 : (1 : ℝ) ≤ Real.log x := by
        have := (E1081Part4.basic_scale_bounds hx).2.2.2.2.1; linarith only [this]
      have h1 : Real.log x ^ ((7 : ℝ) / 100) ≤
          Real.log x ^ (((48 : ℝ) / 100 - E1081Part4.betaConst / 2) - (Erdos1081.alpha + 1 / 100)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 hgap
      have h2 : (24 : ℝ) ≤ Real.log x ^ ((7 : ℝ) / 100) := by
        rw [Real.rpow_def_of_pos hu_pos]
        have : (24 : ℝ) ≤ Real.log (Real.log x) * (7 / 100 : ℝ) + 1 := by linarith only [ht_ge]
        exact this.trans (Real.add_one_le_exp _)
      linarith only [h1, h2]
    have hmul : (24 : ℝ) * Real.log x ^ (Erdos1081.alpha + 1 / 100) ≤
        Real.log x ^ ((48 : ℝ) / 100 - E1081Part4.betaConst / 2) := by
      have := mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg hu_pos.le (Erdos1081.alpha + 1 / 100))
      rw [← Real.rpow_add hu_pos, sub_add_cancel] at this
      exact this
    have hmulx := mul_le_mul_of_nonneg_left hmul hx_pos.le
    linarith only [hmulx]
  exact hsum_le.trans hfinal
