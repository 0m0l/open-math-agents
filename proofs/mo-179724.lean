import OMAStatements.S_mo_179724
import Mathlib

open OMA.S_mo_179724

namespace OMAMo179724Proof

private lemma rel_HE (k : Type) [Field k] :
    H' k * E' k - E' k * H' k = (2 : k) • E' k := by
  simpa only [map_sub, map_mul, map_smul, H', E'] using RingQuot.mkAlgHom_rel k (Sl2Rel.he (k := k))

private lemma rel_HF (k : Type) [Field k] :
    H' k * F' k - F' k * H' k = (-2 : k) • F' k := by
  simpa only [map_sub, map_mul, map_smul, H', F'] using RingQuot.mkAlgHom_rel k (Sl2Rel.hf (k := k))

private lemma rel_EF (k : Type) [Field k] :
    E' k * F' k - F' k * E' k = H' k := by
  simpa only [map_sub, map_mul, H', E', F'] using RingQuot.mkAlgHom_rel k (Sl2Rel.ef (k := k))

private lemma H_mul_E (k : Type) [Field k] : H' k * E' k = E' k * (H' k + 2) := by
  have h := rel_HE k
  have h1 : H' k * E' k = E' k * H' k + (2 : k) • E' k := eq_add_of_sub_eq' h
  rw [h1, mul_add, Algebra.smul_def, map_ofNat]
  rw [show (2 : Usl2 k) * E' k = E' k * 2 from (Nat.cast_commute 2 (E' k)).eq]

private lemma H_mul_F (k : Type) [Field k] : H' k * F' k = F' k * (H' k - 2) := by
  have h := rel_HF k
  have h1 : H' k * F' k = F' k * H' k + (-2 : k) • F' k := eq_add_of_sub_eq' h
  rw [h1, mul_sub, Algebra.smul_def, map_neg, map_ofNat]
  rw [show (-(2 : Usl2 k)) * F' k = -(F' k * 2) by
    have hneg : (-(2 : Usl2 k)) * F' k = -((2 : Usl2 k) * F' k) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])
    rw [hneg]; congr 1; exact (Nat.cast_commute 2 (F' k)).eq]
  abel

private lemma F_mul_H (k : Type) [Field k] : F' k * H' k = (H' k + 2) * F' k := by
  have h := H_mul_F k
  calc F' k * H' k = F' k * (H' k - 2) + 2 * F' k := by
        rw [mul_sub, show F' k * (2 : Usl2 k) = 2 * F' k from (Nat.cast_commute 2 (F' k)).symm.eq]; abel
    _ = H' k * F' k + 2 * F' k := by rw [← h]
    _ = (H' k + 2) * F' k := by rw [add_mul]

private lemma casimir_alt (k : Type) [Field k] [CharZero k] :
    casimir k = (1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k := by
  unfold casimir
  have hef := rel_EF k
  have hEF : E' k * F' k = F' k * E' k + H' k := eq_add_of_sub_eq' hef
  rw [hEF]
  have hsq : (H' k - 1) ^ 2 - (H' k + 1) ^ 2 = -((4 : k) • H' k) := by
    rw [Algebra.smul_def, map_ofNat]; simp only [sq, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
    have h4 : (4 : Usl2 k) * H' k = H' k + H' k + H' k + H' k := by
      rw [show (4 : Usl2 k) = 1 + 1 + 1 + 1 by norm_num, add_mul, add_mul, add_mul, one_mul]
    rw [h4]; abel
  calc (1 / 4 : k) • (H' k - 1) ^ 2 + (F' k * E' k + H' k)
      = (1 / 4 : k) • ((H' k - 1) ^ 2 + (4 : k) • H' k) + F' k * E' k := by
        rw [smul_add, smul_smul, show (1 / 4 : k) * 4 = 1 by field_simp, one_smul]; abel
    _ = (1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k := by
        congr 1; congr 1
        calc (H' k - 1) ^ 2 + (4 : k) • H' k
            = (H' k + 1) ^ 2 + ((H' k - 1) ^ 2 - (H' k + 1) ^ 2) + (4 : k) • H' k := by abel
          _ = (H' k + 1) ^ 2 + -((4 : k) • H' k) + (4 : k) • H' k := by rw [hsq]
          _ = (H' k + 1) ^ 2 := by abel

private lemma casimir_comm_H (k : Type) [Field k] [CharZero k] :
    Commute (casimir k) (H' k) := by
  unfold Commute SemiconjBy casimir
  have hEF : E' k * F' k * H' k = H' k * (E' k * F' k) := by
    calc E' k * F' k * H' k = E' k * (F' k * H' k) := mul_assoc _ _ _
      _ = E' k * ((H' k + 2) * F' k) := by rw [F_mul_H]
      _ = (E' k * (H' k + 2)) * F' k := (mul_assoc _ _ _).symm
      _ = (H' k * E' k) * F' k := by rw [← H_mul_E]
      _ = H' k * (E' k * F' k) := mul_assoc _ _ _
  have hsq : (H' k - 1) ^ 2 * H' k = H' k * (H' k - 1) ^ 2 := by
    rw [sq]; simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq, hEF]

private lemma casimir_comm_E (k : Type) [Field k] [CharZero k] :
    Commute (casimir k) (E' k) := by
  unfold Commute SemiconjBy
  have hL : casimir k * E' k = ((1 / 4 : k) • (H' k - 1) ^ 2 + E' k * F' k) * E' k := rfl
  have hR : E' k * casimir k = E' k * ((1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k) := by
    rw [← casimir_alt]
  rw [hL, hR, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc (E' k) (F' k) (E' k)]
  congr 1; congr 1
  have h1 : (H' k - 1) * E' k = E' k * (H' k + 1) := by
    rw [sub_mul, one_mul, H_mul_E, mul_add]; noncomm_ring
  simp only [sq]
  calc (H' k - 1) * (H' k - 1) * E' k
      = (H' k - 1) * ((H' k - 1) * E' k) := mul_assoc _ _ _
    _ = (H' k - 1) * (E' k * (H' k + 1)) := by rw [h1]
    _ = ((H' k - 1) * E' k) * (H' k + 1) := (mul_assoc _ _ _).symm
    _ = E' k * (H' k + 1) * (H' k + 1) := by rw [h1]
    _ = E' k * ((H' k + 1) * (H' k + 1)) := mul_assoc _ _ _

private lemma casimir_comm_F (k : Type) [Field k] [CharZero k] :
    Commute (casimir k) (F' k) := by
  unfold Commute SemiconjBy
  have hL : casimir k * F' k = ((1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k) * F' k := by
    rw [← casimir_alt]
  have hR : F' k * casimir k = F' k * ((1 / 4 : k) • (H' k - 1) ^ 2 + E' k * F' k) := rfl
  rw [hL, hR, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc (F' k) (E' k) (F' k)]
  congr 1; congr 1
  have h1 : (H' k + 1) * F' k = F' k * (H' k - 1) := by
    calc (H' k + 1) * F' k = H' k * F' k + F' k := by rw [add_mul, one_mul]
      _ = F' k * (H' k - 2) + F' k := by rw [H_mul_F]
      _ = F' k * ((H' k - 2) + 1) := by rw [mul_add, mul_one]
      _ = F' k * (H' k - 1) := by congr 1; rw [show (2 : Usl2 k) = 1 + 1 by norm_num]; abel
  simp only [sq]
  calc (H' k + 1) * (H' k + 1) * F' k
      = (H' k + 1) * ((H' k + 1) * F' k) := mul_assoc _ _ _
    _ = (H' k + 1) * (F' k * (H' k - 1)) := by rw [h1]
    _ = ((H' k + 1) * F' k) * (H' k - 1) := (mul_assoc _ _ _).symm
    _ = F' k * (H' k - 1) * (H' k - 1) := by rw [h1]
    _ = F' k * ((H' k - 1) * (H' k - 1)) := mul_assoc _ _ _

private lemma casimir_central (k : Type) [Field k] [CharZero k] (u : Usl2 k) :
    casimir k * u = u * casimir k := by
  have hmk : ∀ x : FreeAlgebra k (Fin 3),
      casimir k * RingQuot.mkAlgHom k (Sl2Rel k) x = RingQuot.mkAlgHom k (Sl2Rel k) x * casimir k := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r => simp [Algebra.commutes]
    | grade1 i =>
      fin_cases i
      · exact casimir_comm_E k
      · exact casimir_comm_F k
      · exact casimir_comm_H k
    | mul a b iha ihb =>
      rw [map_mul, ← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
    | add a b iha ihb =>
      rw [map_add, mul_add, add_mul, iha, ihb]
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (Sl2Rel k) u
  exact hmk x

private lemma coeff_sinhOverH (k : Type) [Field k] (n : ℕ) :
    PowerSeries.coeff n (sinhOverH k) = if n % 2 = 0 then ((n + 1).factorial : k)⁻¹ else 0 := by
  simp [sinhOverH]

private lemma coeff_sinhSqOverH2 (k : Type) [Field k] (n : ℕ) :
    PowerSeries.coeff n (sinhSqOverH2 k) = if n % 2 = 0 then (2 : k) ^ (n + 1) / ((n + 2).factorial : k) else 0 := by
  simp [sinhSqOverH2]

private lemma sinhSq_eq_mul (k : Type) [Field k] [CharZero k] :
    sinhSqOverH2 k = sinhOverH k * sinhOverH k := by
  ext n
  rw [coeff_sinhSqOverH2, PowerSeries.coeff_mul]
  simp_rw [coeff_sinhOverH]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have hm : n = 2 * (n / 2) := by omega
    set m := n / 2 with hm_def
    rw [hm]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
        (if p.1 % 2 = 0 then ((p.1 + 1).factorial : k)⁻¹ else 0) *
        (if p.2 % 2 = 0 then ((p.2 + 1).factorial : k)⁻¹ else 0)) =
        ∑ j ∈ Finset.range (m + 1), ((2 * j + 1).factorial : k)⁻¹ * ((2 * (m - j) + 1).factorial : k)⁻¹ := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        (if a % 2 = 0 then ((a + 1).factorial : k)⁻¹ else 0) *
        (if b % 2 = 0 then ((b + 1).factorial : k)⁻¹ else 0))]
      have : ∀ a ∈ Finset.range (2 * m + 1),
          (if a % 2 = 0 then ((a + 1).factorial : k)⁻¹ else 0) *
          (if (2 * m - a) % 2 = 0 then ((2 * m - a + 1).factorial : k)⁻¹ else 0) =
          if a % 2 = 0 then ((a + 1).factorial : k)⁻¹ * ((2 * m - a + 1).factorial : k)⁻¹ else 0 := by
        intro a ha; by_cases h : a % 2 = 0
        · rw [if_pos h, if_pos (by omega), if_pos h]
        · rw [if_neg h, zero_mul, if_neg h]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
      refine Finset.sum_bij (fun a _ => a / 2) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_filter] at ha₁ ha₂; omega
      · intro j hj; refine ⟨2 * j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro a ha; simp only [Finset.mem_filter] at ha
        rw [show 2 * (a / 2) = a by omega, show 2 * (m - a / 2) = 2 * m - a by omega]
    rw [hsum]
    have hfac : ((2 * m + 2).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbin : (∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 2) (2 * j + 1) : k)) = (2 : k) ^ (2 * m + 1) := by
      have h1 : (1 + (1 : k)) ^ (2 * m + 2) = ∑ r ∈ Finset.range (2 * m + 3), (Nat.choose (2 * m + 2) r : k) := by
        rw [add_pow]; simp
      have h2 : (1 + (-1 : k)) ^ (2 * m + 2) = ∑ r ∈ Finset.range (2 * m + 3), (-1 : k) ^ r * (Nat.choose (2 * m + 2) r : k) := by
        rw [add_comm (1 : k) (-1), add_pow]; simp [mul_comm]
      have hdiff : (1 + (1 : k)) ^ (2 * m + 2) - (1 + (-1 : k)) ^ (2 * m + 2) =
          ∑ r ∈ Finset.range (2 * m + 3), (1 - (-1 : k) ^ r) * (Nat.choose (2 * m + 2) r : k) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]; congr 1; ext r; ring
      have h0 : (1 + (-1 : k)) ^ (2 * m + 2) = 0 := by norm_num
      rw [h0, sub_zero, show (1 + (1 : k)) ^ (2 * m + 2) = 2 * (2 : k) ^ (2 * m + 1) by norm_num; ring] at hdiff
      have hfilt : (∑ r ∈ Finset.range (2 * m + 3), (1 - (-1 : k) ^ r) * (Nat.choose (2 * m + 2) r : k)) =
          2 * ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 2) (2 * j + 1) : k) := by
        rw [Finset.mul_sum]
        have hev : ∀ r ∈ Finset.range (2 * m + 3),
            (1 - (-1 : k) ^ r) * (Nat.choose (2 * m + 2) r : k) =
            if r % 2 = 1 then 2 * (Nat.choose (2 * m + 2) r : k) else 0 := by
          intro r _
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht, if_neg (by omega), show (-1 : k) ^ (t + t) = 1 by rw [← two_mul, pow_mul]; norm_num]; ring
          · rw [ht, if_pos (by omega), show (-1 : k) ^ (2 * t + 1) = -1 by rw [pow_add, pow_mul]; norm_num]; ring
        rw [Finset.sum_congr rfl hev, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_filter] at hr₁ hr₂; omega
        · intro j hj; refine ⟨2 * j + 1, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro r hr; simp only [Finset.mem_filter] at hr
          rw [show 2 * (r / 2) + 1 = r by omega]
      rw [hfilt] at hdiff
      have h2ne : (2 : k) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h2ne hdiff.symm
    apply mul_left_cancel₀ hfac
    rw [mul_div_cancel₀ _ hfac, ← hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 1 ≤ 2 * m + 2 by omega)
    rw [show 2 * m + 2 - (2 * j + 1) = 2 * (m - j) + 1 by omega] at hch
    have hch_k : (Nat.choose (2 * m + 2) (2 * j + 1) : k) * ((2 * j + 1).factorial : k) * ((2 * (m - j) + 1).factorial : k) =
        ((2 * m + 2).factorial : k) := by exact_mod_cast hch
    have hf1 : ((2 * j + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (m - j) + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linear_combination hch_k
  · rw [if_neg hn]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % 2 = 0
    · rw [if_neg (by omega : p.2 % 2 ≠ 0), mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma numSeries_mul (k : Type) [Field k] [CharZero k] (R : Type) [Ring R] [Algebra k R]
    (x c : R) (hxc : Commute x c) :
    PowerSeries.C (x ^ 2 - (4 : k) • c) * numSeries (k := k) x c =
      (2 : k) • (coshMinusOneOverH2 (k := k) x -
        PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • c) ^ (n / 2 + 1) else 0) := by
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, map_sub]
  simp only [numSeries, coshMinusOneOverH2, PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · simp only [if_pos hn]
    have hcm : Commute (x ^ 2) ((4 : k) • c) := (hxc.pow_left 2).smul_right 4
    have hgeom := hcm.mul_geom_sum₂ (n / 2 + 1)
    rw [mul_smul_comm, show (x ^ 2 - (4 : k) • c) * ∑ i ∈ Finset.range (n / 2 + 1), (x ^ 2) ^ i * ((4 : k) • c) ^ (n / 2 - i) = (x ^ 2) ^ (n / 2 + 1) - ((4 : k) • c) ^ (n / 2 + 1) by simpa using hgeom, smul_sub, ← pow_mul, show 2 * (n / 2 + 1) = n + 2 by omega]
    simp only [smul_sub, smul_smul, div_eq_mul_inv]
  · simp [if_neg hn]

private lemma coeff_map_inv_eq {k R : Type} [Field k] [Ring R] [Algebra k R]
    (s : PowerSeries k) (hs : PowerSeries.coeff 0 s = 1) :
    PowerSeries.map (algebraMap k R) s * PowerSeries.map (algebraMap k R) s⁻¹ = 1 ∧
    PowerSeries.map (algebraMap k R) s⁻¹ * PowerSeries.map (algebraMap k R) s = 1 := by
  have hu : IsUnit (PowerSeries.constantCoeff s) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs]; exact isUnit_one
  have h1 : s * s⁻¹ = 1 := PowerSeries.mul_inv_cancel s (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs]; norm_num)
  have h2 : s⁻¹ * s = 1 := by rwa [mul_comm]
  exact ⟨by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩

private lemma coeff_zero_inv_one {k : Type} [Field k] (s : PowerSeries k) (hs : PowerSeries.coeff 0 s = 1) :
    PowerSeries.coeff 0 s⁻¹ = 1 := by
  have h1 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel s (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs]; norm_num))
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, one_mul, PowerSeries.coeff_zero_one] at h1
  exact h1

private lemma coeff_one_inv_even {k : Type} [Field k] (s : PowerSeries k)
    (hs0 : PowerSeries.coeff 0 s = 1) (hs1 : PowerSeries.coeff 1 s = 0) :
    PowerSeries.coeff 1 s⁻¹ = 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel s (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs0]; norm_num))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a s * PowerSeries.coeff b s⁻¹),
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp [hs0, hs1] at h1
  exact h1

private lemma isUnit_of_coeff_zero_one {R : Type} [Ring R] (f : PowerSeries R)
    (h0 : PowerSeries.coeff 0 f = 1) : IsUnit f := by
  -- Construct inverse g by strong recursion on coeff n g: g 0 = 1, g (n+1) = - ∑_{k=1}^{n+1} f k * g (n+1-k)
  let g_fn : ℕ → R := fun n => Nat.strongRecOn (motive := fun _ => R) n fun k rec =>
    if hk : k = 0 then 1
    else -∑ i ∈ (Finset.Icc 1 k).attach, PowerSeries.coeff i.1 f * rec (k - i.1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
  have hg0 : g_fn 0 = 1 := by
    dsimp only [g_fn]; rw [Nat.strongRecOn_eq]; simp
  have hgs : ∀ n : ℕ, n ≠ 0 → g_fn n = -∑ i ∈ Finset.Icc 1 n, PowerSeries.coeff i f * g_fn (n - i) := by
    intro n hn
    have h1 : g_fn n = -∑ i ∈ (Finset.Icc 1 n).attach, PowerSeries.coeff i.1 f * g_fn (n - i.1) := by
      dsimp only [g_fn]; rw [Nat.strongRecOn_eq]; simp only [dif_neg hn]
    rw [h1, Finset.sum_attach (Finset.Icc 1 n) (fun i => PowerSeries.coeff i f * g_fn (n - i))]
  let g : PowerSeries R := PowerSeries.mk g_fn
  have hfg : f * g = 1 := by
    ext n; rw [PowerSeries.coeff_mul]
    rcases n with _ | n
    · simp [h0, g, hg0]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)]
      rw [Finset.sum_range_succ']
      simp only [h0, one_mul, g, PowerSeries.coeff_mk, hgs (n + 1) (Nat.succ_ne_zero n), Nat.sub_zero]
      have hre : (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff (i + 1) f * g_fn (n + 1 - (i + 1))) =
          ∑ i ∈ Finset.Icc 1 (n + 1), PowerSeries.coeff i f * g_fn (n + 1 - i) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro a b _ _ h; omega
        · intro j hj; refine ⟨j - 1, ?_, by simp only [Finset.mem_Icc] at hj; omega⟩
          simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro i _; rfl
      rw [hre, add_neg_cancel, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
  -- Also construct left inverse g' similarly so f is a two-sided unit!
  let gL_fn : ℕ → R := fun n => Nat.strongRecOn (motive := fun _ => R) n fun k rec =>
    if hk : k = 0 then 1
    else -∑ i ∈ (Finset.Icc 1 k).attach, rec (k - i.1) (by have := (Finset.mem_Icc.mp i.2).1; omega) * PowerSeries.coeff i.1 f
  have hgL0 : gL_fn 0 = 1 := by
    dsimp only [gL_fn]; rw [Nat.strongRecOn_eq]; simp
  have hgLs : ∀ n : ℕ, n ≠ 0 → gL_fn n = -∑ i ∈ Finset.Icc 1 n, gL_fn (n - i) * PowerSeries.coeff i f := by
    intro n hn
    have h1 : gL_fn n = -∑ i ∈ (Finset.Icc 1 n).attach, gL_fn (n - i.1) * PowerSeries.coeff i.1 f := by
      dsimp only [gL_fn]; rw [Nat.strongRecOn_eq]; simp only [dif_neg hn]
    rw [h1, Finset.sum_attach (Finset.Icc 1 n) (fun i => gL_fn (n - i) * PowerSeries.coeff i f)]
  let gL : PowerSeries R := PowerSeries.mk gL_fn
  have hgLf : gL * f = 1 := by
    ext n; rw [PowerSeries.coeff_mul]
    rcases n with _ | n
    · simp [h0, gL, hgL0]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a gL * PowerSeries.coeff b f)]
      rw [Finset.sum_range_succ]
      simp only [h0, mul_one, gL, PowerSeries.coeff_mk, hgLs (n + 1) (Nat.succ_ne_zero n), Nat.sub_self]
      have hre : (∑ i ∈ Finset.range (n + 1), gL_fn i * PowerSeries.coeff (n + 1 - i) f) =
          ∑ i ∈ Finset.Icc 1 (n + 1), gL_fn (n + 1 - i) * PowerSeries.coeff i f := by
        refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
        · intro j hj; refine ⟨n + 1 - j, ?_, by simp only [Finset.mem_Icc] at hj; omega⟩
          simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_range] at hi; rw [show n + 1 - (n + 1 - i) = i by omega]
      rw [hre, add_neg_cancel, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
  have hg_eq : gL = g := calc gL = gL * 1 := (mul_one gL).symm
    _ = gL * (f * g) := by rw [hfg]
    _ = (gL * f) * g := (mul_assoc _ _ _).symm
    _ = 1 * g := by rw [hgLf]
    _ = g := one_mul g
  exact ⟨⟨f, g, hfg, hg_eq ▸ hgLf⟩, rfl⟩

private lemma main_proof (k : Type) [Field k] [CharZero k] :
    (∀ u : Usl2 k, casimir k * u = u * casimir k) ∧
    (casimir k = (1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k) ∧
    (sinhSqOverH2 k = sinhOverH k * sinhOverH k) ∧
    (PowerSeries.coeff 0 (sinhOverH k) = 1 ∧ PowerSeries.coeff 0 (sinhSqOverH2 k) = 1) ∧
    (∀ (R : Type) [Ring R] [Algebra k R] (x c : R), Commute x c →
      PowerSeries.C (x ^ 2 - (4 : k) • c) * numSeries (k := k) x c =
      (2 : k) • (coshMinusOneOverH2 (k := k) x -
        PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • c) ^ (n / 2 + 1) else 0)) ∧
    (phiH k * phiE k - phiE k * phiH k = (2 : k) • phiE k) ∧
    (phiH k * phiF k - phiF k * phiH k = (-2 : k) • phiF k) ∧
    (phiE k * phiF k - phiF k * phiE k = quantumBracket (k := k) (H' k)) ∧
    (PowerSeries.coeff 0 (phiE k) = E' k ∧ PowerSeries.coeff 1 (phiE k) = 0 ∧
      PowerSeries.coeff 0 (phiF k) = F' k ∧ PowerSeries.coeff 1 (phiF k) = 0 ∧
      PowerSeries.coeff 0 (phiH k) = H' k ∧ PowerSeries.coeff 1 (phiH k) = 0) ∧
    (phiCq k = casimirMap (k := k) (casimir k)) ∧
    (PowerSeries.coeff 0 (casimirMap (k := k) (casimir k)) = casimir k ∧
      PowerSeries.coeff 1 (casimirMap (k := k) (casimir k)) = 0) ∧
    (IsUnit (gSeries (k := k) (H' k - 1) (casimir k))) ∧
    (∀ (f : PowerSeries (Usl2 k)), ∃ g : FreeAlgebra k (Fin 3),
      PowerSeries.coeff 0 (phiLift k g) = PowerSeries.coeff 0 f) := by
  have hs0 : PowerSeries.coeff 0 (sinhOverH k) = 1 := by simp [sinhOverH]
  have hs1 : PowerSeries.coeff 1 (sinhOverH k) = 0 := by simp [sinhOverH]
  have hs20 : PowerSeries.coeff 0 (sinhSqOverH2 k) = 1 := by norm_num [sinhSqOverH2]
  have hs21 : PowerSeries.coeff 1 (sinhSqOverH2 k) = 0 := by simp [sinhSqOverH2]
  have hS2_mul_inv := coeff_map_inv_eq (k := k) (R := Usl2 k) (sinhSqOverH2 k) hs20
  have hS1_mul_inv := coeff_map_inv_eq (k := k) (R := Usl2 k) (sinhOverH k) hs0
  -- Commutation helpers for gSeries
  have hcomm_C_num : ∀ (a x c : Usl2 k), Commute a x → Commute a c →
      PowerSeries.C a * numSeries (k := k) x c = numSeries (k := k) x c * PowerSeries.C a := by
    intro a x c hax hac; ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
    simp only [numSeries, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · simp only [if_pos hn, mul_smul_comm, smul_mul_assoc]; congr 1
      rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext j
      exact ((hax.pow_right 2).pow_right j).mul_right ((hac.smul_right 4).pow_right _)
    · simp [if_neg hn]
  have hcomm_C_map : ∀ (a : Usl2 k) (s : PowerSeries k),
      PowerSeries.C a * PowerSeries.map (algebraMap k (Usl2 k)) s =
      PowerSeries.map (algebraMap k (Usl2 k)) s * PowerSeries.C a := by
    intro a s; ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    exact (Algebra.commutes (R := k) _ a).symm
  have hF_comm_g : PowerSeries.C (F' k) * gSeries (k := k) (H' k - 1) (casimir k) =
      gSeries (k := k) (H' k + 1) (casimir k) * PowerSeries.C (F' k) := by
    unfold gSeries
    rw [← mul_assoc, mul_assoc _ (PowerSeries.map _ _), ← hcomm_C_map, ← mul_assoc]
    congr 1; ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
    simp only [numSeries, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · simp only [if_pos hn, mul_smul_comm, smul_mul_assoc]; congr 1
      rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext j
      have hFH : F' k * (H' k - 1) = (H' k + 1) * F' k := by
        calc F' k * (H' k - 1) = F' k * H' k - F' k := by rw [mul_sub, mul_one]
          _ = (H' k + 2) * F' k - F' k := by rw [F_mul_H]
          _ = (H' k + 1) * F' k := by noncomm_ring
      have hFH2_1 : F' k * (H' k - 1) ^ 2 = (H' k + 1) ^ 2 * F' k := by
        simp only [sq]; rw [← mul_assoc, hFH, mul_assoc, hFH, mul_assoc]
      have hFH2 : ∀ m : ℕ, F' k * ((H' k - 1) ^ 2) ^ m = ((H' k + 1) ^ 2) ^ m * F' k := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          calc F' k * ((H' k - 1) ^ 2) ^ (m + 1)
              = (F' k * (H' k - 1) ^ 2) * ((H' k - 1) ^ 2) ^ m := by rw [pow_succ', ← mul_assoc]
            _ = (H' k + 1) ^ 2 * (F' k * ((H' k - 1) ^ 2) ^ m) := by rw [hFH2_1, mul_assoc]
            _ = ((H' k + 1) ^ 2) ^ (m + 1) * F' k := by rw [ih, ← mul_assoc, ← pow_succ']
      have hFC : ∀ m : ℕ, F' k * ((4 : k) • casimir k) ^ m = ((4 : k) • casimir k) ^ m * F' k := by
        intro m; have h := ((Commute.symm (casimir_comm_F k)).smul_right 4).pow_right m
        exact h
      rw [← mul_assoc, hFH2 j, mul_assoc, hFC, ← mul_assoc]
    · simp [if_neg hn]
  have hHE : phiH k * phiE k - phiE k * phiH k = (2 : k) • phiE k := by
    unfold phiH phiE
    have hg : PowerSeries.C (H' k) * gSeries (k := k) (H' k - 1) (casimir k) =
        gSeries (k := k) (H' k - 1) (casimir k) * PowerSeries.C (H' k) := by
      unfold gSeries
      rw [← mul_assoc, hcomm_C_num _ _ _ (by unfold Commute SemiconjBy; simp only [mul_sub, sub_mul, mul_one, one_mul]) (casimir_comm_H k).symm,
        mul_assoc, hcomm_C_map, ← mul_assoc]
    calc phiH k * phiE k - phiE k * phiH k
        = (PowerSeries.C (H' k) * gSeries (k := k) (H' k - 1) (casimir k)) * PowerSeries.C (E' k) -
          gSeries (k := k) (H' k - 1) (casimir k) * (PowerSeries.C (E' k) * PowerSeries.C (H' k)) := by
            simp only [phiH, phiE, mul_assoc]
      _ = gSeries (k := k) (H' k - 1) (casimir k) * (PowerSeries.C (H' k) * PowerSeries.C (E' k) - PowerSeries.C (E' k) * PowerSeries.C (H' k)) := by
            rw [hg, mul_assoc, mul_sub]
      _ = gSeries (k := k) (H' k - 1) (casimir k) * PowerSeries.C ((2 : k) • E' k) := by
            rw [← map_mul, ← map_mul, ← map_sub, rel_HE]
      _ = (2 : k) • (gSeries (k := k) (H' k - 1) (casimir k) * PowerSeries.C (E' k)) := by
            rw [show PowerSeries.C ((2 : k) • E' k) = (2 : k) • PowerSeries.C (E' k) by
              ext n; cases n <;> simp [PowerSeries.coeff_C], mul_smul_comm]
  have hHF : phiH k * phiF k - phiF k * phiH k = (-2 : k) • phiF k := by
    unfold phiH phiF; rw [← map_mul, ← map_mul, ← map_sub, rel_HF]
    ext n; cases n with
    | zero => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_true]
    | succ n => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_false, Nat.succ_ne_zero, smul_zero, neg_zero]
  -- Shared identity for [phiE, phiF] and phiCq!
  have hEF_cas : E' k * F' k = casimir k - (1 / 4 : k) • (H' k - 1) ^ 2 := by
    unfold casimir; abel
  have hFE_cas : F' k * E' k = casimir k - (1 / 4 : k) • (H' k + 1) ^ 2 := by
    rw [casimir_alt]; abel
  have hphiEF_eq : phiE k * phiF k =
      ((1 / 2 : k) • ((PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • casimir k) ^ (n / 2 + 1) else 0) -
        coshMinusOneOverH2 (k := k) (H' k - 1))) * PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ := by
    unfold phiE phiF gSeries
    rw [mul_assoc, mul_assoc, ← map_mul, hEF_cas]
    have hswap : PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ * PowerSeries.C (casimir k - (1 / 4 : k) • (H' k - 1) ^ 2) =
        PowerSeries.C (casimir k - (1 / 4 : k) • (H' k - 1) ^ 2) * PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ :=
      (hcomm_C_map _ _).symm
    have hCsm : PowerSeries.C (-(1 / 4 : k) • ((H' k - 1) ^ 2 - (4 : k) • casimir k)) =
        -(1 / 4 : k) • PowerSeries.C ((H' k - 1) ^ 2 - (4 : k) • casimir k) := by
      ext n; cases n with
      | zero => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_true]
      | succ n => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_false, Nat.succ_ne_zero, smul_zero, neg_zero]
    have hx1 : Commute (casimir k) (H' k - 1) := (casimir_comm_H k).sub_right (Commute.one_right _)
    rw [hswap, ← mul_assoc,
      show casimir k - (1 / 4 : k) • (H' k - 1) ^ 2 = -(1 / 4 : k) • ((H' k - 1) ^ 2 - (4 : k) • casimir k) by
        rw [smul_sub, smul_smul]; norm_num; abel,
      hCsm, mul_smul_comm,
      (hcomm_C_num _ _ _ (((Commute.refl _).pow_left 2).sub_left (hx1.smul_left 4))
        ((hx1.symm.pow_left 2).sub_left ((Commute.refl _).smul_left 4))).symm]
    have hnm := numSeries_mul k (Usl2 k) (H' k - 1) (casimir k) hx1.symm
    rw [hnm, smul_smul]
    congr 1; norm_num; rw [← smul_neg, neg_sub]
  have hphiFE_eq : phiF k * phiE k =
      ((1 / 2 : k) • ((PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • casimir k) ^ (n / 2 + 1) else 0) -
        coshMinusOneOverH2 (k := k) (H' k + 1))) * PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ := by
    unfold phiE phiF
    rw [← mul_assoc, hF_comm_g, mul_assoc, ← map_mul, hFE_cas]
    unfold gSeries
    have hCsm : PowerSeries.C (-(1 / 4 : k) • ((H' k + 1) ^ 2 - (4 : k) • casimir k)) =
        -(1 / 4 : k) • PowerSeries.C ((H' k + 1) ^ 2 - (4 : k) • casimir k) := by
      ext n; cases n with
      | zero => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_true]
      | succ n => simp only [PowerSeries.coeff_C, map_neg, PowerSeries.coeff_smul, ite_false, Nat.succ_ne_zero, smul_zero, neg_zero]
    have hx2 : Commute (casimir k) (H' k + 1) := (casimir_comm_H k).add_right (Commute.one_right _)
    rw [mul_assoc, (hcomm_C_map _ _).symm, ← mul_assoc,
      show casimir k - (1 / 4 : k) • (H' k + 1) ^ 2 = -(1 / 4 : k) • ((H' k + 1) ^ 2 - (4 : k) • casimir k) by
        rw [smul_sub, smul_smul]; norm_num; abel,
      hCsm, mul_smul_comm,
      (hcomm_C_num _ _ _ (((Commute.refl _).pow_left 2).sub_left (hx2.smul_left 4))
        ((hx2.symm.pow_left 2).sub_left ((Commute.refl _).smul_left 4))).symm]
    have hnm := numSeries_mul k (Usl2 k) (H' k + 1) (casimir k) hx2.symm
    rw [hnm, smul_smul]
    congr 1; norm_num; rw [← smul_neg, neg_sub]
  have hcosh_diff : (1 / 2 : k) • (coshMinusOneOverH2 (k := k) (H' k + 1) - coshMinusOneOverH2 (k := k) (H' k - 1)) =
      PowerSeries.map (algebraMap k (Usl2 k)) (sinhOverH k) * sinhArgOverH (k := k) (H' k) := by
    ext n
    rw [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_mul]
    simp only [coshMinusOneOverH2, sinhArgOverH, PowerSeries.coeff_mk, PowerSeries.coeff_map, coeff_sinhOverH]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_pos hn]
      set m := n / 2 with hm_def
      have hm : n = 2 * m := by omega
      rw [hm]
      have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
          algebraMap k (Usl2 k) (if p.1 % 2 = 0 then ((p.1 + 1).factorial : k)⁻¹ else 0) *
          (if p.2 % 2 = 0 then ((p.2 + 1).factorial : k)⁻¹ • H' k ^ (p.2 + 1) else 0)) =
          ∑ j ∈ Finset.range (m + 1), (((2 * j + 1).factorial : k)⁻¹ * ((2 * (m - j) + 1).factorial : k)⁻¹) • H' k ^ (2 * (m - j) + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          algebraMap k (Usl2 k) (if a % 2 = 0 then ((a + 1).factorial : k)⁻¹ else 0) *
          (if b % 2 = 0 then ((b + 1).factorial : k)⁻¹ • H' k ^ (b + 1) else 0))]
        have hstep : ∀ a ∈ Finset.range (2 * m + 1),
            algebraMap k (Usl2 k) (if a % 2 = 0 then ((a + 1).factorial : k)⁻¹ else 0) *
            (if (2 * m - a) % 2 = 0 then ((2 * m - a + 1).factorial : k)⁻¹ • H' k ^ (2 * m - a + 1) else 0) =
            if a % 2 = 0 then (((a + 1).factorial : k)⁻¹ * ((2 * m - a + 1).factorial : k)⁻¹) • H' k ^ (2 * m - a + 1) else 0 := by
          intro a _; by_cases h : a % 2 = 0
          · rw [if_pos h, if_pos (by omega), if_pos h, ← Algebra.smul_def, smul_smul]
          · rw [if_neg h, map_zero, zero_mul, if_neg h]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        refine Finset.sum_bij (fun a _ => a / 2) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_filter] at ha₁ ha₂; omega
        · intro j hj; refine ⟨2 * j, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro a ha; simp only [Finset.mem_filter] at ha
          rw [show 2 * (a / 2) = a by omega, show 2 * (m - a / 2) = 2 * m - a by omega]
      rw [hsum]
      have hfac : ((2 * m + 2).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2ne : (2 : k) ≠ 0 := by norm_num
      rw [show (((2 * m + 2).factorial : k)⁻¹) • (H' k + 1) ^ (2 * m + 2) -
          (((2 * m + 2).factorial : k)⁻¹) • (H' k - 1) ^ (2 * m + 2) =
          (((2 * m + 2).factorial : k)⁻¹) • ((H' k + 1) ^ (2 * m + 2) - (H' k - 1) ^ (2 * m + 2)) by
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_sub], smul_smul]
      have hbin : (H' k + 1) ^ (2 * m + 2) - (H' k - 1) ^ (2 * m + 2) =
          (2 : k) • ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m + 2) (2 * j + 1) : k) • H' k ^ (2 * (m - j) + 1) := by
        rw [(Commute.one_right (H' k)).add_pow, sub_eq_add_neg (H' k) 1, ((Commute.one_right (H' k)).neg_right).add_pow, ← Finset.sum_sub_distrib, Finset.smul_sum]
        have hstep : ∀ r ∈ Finset.range (2 * m + 3),
            H' k ^ r * (1 : Usl2 k) ^ (2 * m + 2 - r) * (Nat.choose (2 * m + 2) r : Usl2 k) -
            H' k ^ r * (-1 : Usl2 k) ^ (2 * m + 2 - r) * (Nat.choose (2 * m + 2) r : Usl2 k) =
            if r % 2 = 1 then (2 : k) • (Nat.choose (2 * m + 2) r : k) • H' k ^ r else 0 := by
          intro r hr
          have hrle : r ≤ 2 * m + 2 := by have := Finset.mem_range.mp hr; omega
          simp only [one_pow, mul_one]
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [if_neg (by omega), show (-1 : Usl2 k) ^ (2 * m + 2 - r) = 1 by
              have hev : Even (2 * m + 2 - r) := ⟨m + 1 - t, by omega⟩
              rw [show (-1 : Usl2 k) = algebraMap k (Usl2 k) (-1) by simp [map_neg, map_one],
                  ← map_pow, hev.neg_one_pow, map_one], mul_one, sub_self]
          · rw [if_pos (by omega), show (-1 : Usl2 k) ^ (2 * m + 2 - r) = -1 by
              have hodd : Odd (2 * m + 2 - r) := ⟨m - t, by omega⟩
              rw [show (-1 : Usl2 k) = algebraMap k (Usl2 k) (-1) by simp [map_neg, map_one],
                  ← map_pow, hodd.neg_one_pow, map_neg, map_one]]
            have hnm : ∀ a b : Usl2 k, (-a) * b = -(a * b) := fun a b =>
              eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])
            have hmn : ∀ a b : Usl2 k, a * (-b) = -(a * b) := fun a b =>
              eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])
            rw [hmn, mul_one, hnm, sub_neg_eq_add, smul_smul, Algebra.smul_def, map_mul, map_ofNat, map_natCast]
            rw [mul_assoc, (Nat.cast_commute (Nat.choose (2 * m + 2) r) (H' k ^ r)).symm.eq, ← two_mul]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => m - r / 2) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj; refine ⟨2 * (m - j) + 1, ?_, by simp only [Finset.mem_range] at hj; omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
          have h1 : 2 * (m - r / 2) + 1 = 2 * m + 2 - r := by omega
          have h2 : 2 * (m - (m - r / 2)) + 1 = r := by omega
          rw [h1, h2, Nat.choose_symm (by omega)]
      rw [hbin, smul_smul, show (1 / 2 : k) * ((2 * m + 2).factorial : k)⁻¹ * 2 = ((2 * m + 2).factorial : k)⁻¹ by field_simp]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      rw [smul_smul]
      congr 1
      have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 1 ≤ 2 * m + 2 by omega)
      rw [show 2 * m + 2 - (2 * j + 1) = 2 * (m - j) + 1 by omega] at hch
      have hch_k : (Nat.choose (2 * m + 2) (2 * j + 1) : k) * ((2 * j + 1).factorial : k) * ((2 * (m - j) + 1).factorial : k) =
          ((2 * m + 2).factorial : k) := by exact_mod_cast hch
      have hf1 : ((2 * j + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((2 * (m - j) + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac, hf1, hf2]
      first | linear_combination hch_k | linear_combination -hch_k
    · rw [if_neg hn, if_neg hn, sub_self, smul_zero]
      symm; refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : p.1 % 2 = 0
      · rw [if_neg (by omega : p.2 % 2 ≠ 0), mul_zero]
      · rw [if_neg h1, map_zero, zero_mul]
  have hinv_sq : (sinhOverH k * sinhOverH k)⁻¹ = (sinhOverH k)⁻¹ * (sinhOverH k)⁻¹ := by
    have hmul : (sinhOverH k * sinhOverH k) * ((sinhOverH k)⁻¹ * (sinhOverH k)⁻¹) = 1 := by
      calc (sinhOverH k * sinhOverH k) * ((sinhOverH k)⁻¹ * (sinhOverH k)⁻¹)
          = sinhOverH k * (sinhOverH k * (sinhOverH k)⁻¹) * (sinhOverH k)⁻¹ := by ring
        _ = 1 := by
            rw [PowerSeries.mul_inv_cancel _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs0]; norm_num),
              mul_one, PowerSeries.mul_inv_cancel _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hs0]; norm_num)]
    calc (sinhOverH k * sinhOverH k)⁻¹
        = (sinhOverH k * sinhOverH k)⁻¹ * ((sinhOverH k * sinhOverH k) * ((sinhOverH k)⁻¹ * (sinhOverH k)⁻¹)) := by rw [hmul, mul_one]
      _ = ((sinhOverH k * sinhOverH k)⁻¹ * (sinhOverH k * sinhOverH k)) * ((sinhOverH k)⁻¹ * (sinhOverH k)⁻¹) := (mul_assoc _ _ _).symm
      _ = (sinhOverH k)⁻¹ * (sinhOverH k)⁻¹ := by
          rw [mul_comm (sinhOverH k * sinhOverH k)⁻¹, PowerSeries.mul_inv_cancel _ (by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, mul_one]; norm_num), one_mul]
  have hswap_antidiag : ∀ (A : PowerSeries (Usl2 k)) (s : PowerSeries k),
      A * PowerSeries.map (algebraMap k (Usl2 k)) s = PowerSeries.map (algebraMap k (Usl2 k)) s * A := by
    intro A s; ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; simp only [Prod.fst_swap, Prod.snd_swap]; omega))
      (fun a _ b _ h => by simpa using congrArg Prod.swap h)
      (fun q hq => ⟨q.swap, Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; simp only [Prod.fst_swap, Prod.snd_swap]; omega), Prod.swap_swap q⟩)
      (fun p _ => by rw [PowerSeries.coeff_map, PowerSeries.coeff_map]; exact (Algebra.commutes (R := k) _ _).symm)
  have hEF : phiE k * phiF k - phiF k * phiE k = quantumBracket (k := k) (H' k) := by
    rw [hphiEF_eq, hphiFE_eq, ← sub_mul, ← smul_sub,
      show (PowerSeries.mk _ - coshMinusOneOverH2 (k := k) (H' k - 1)) -
           (PowerSeries.mk _ - coshMinusOneOverH2 (k := k) (H' k + 1)) =
           coshMinusOneOverH2 (k := k) (H' k + 1) - coshMinusOneOverH2 (k := k) (H' k - 1) by abel,
      hcosh_diff, sinhSq_eq_mul, hinv_sq, map_mul,
      mul_assoc, ← mul_assoc (sinhArgOverH (k := k) (H' k)), hswap_antidiag,
      ← mul_assoc, hS1_mul_inv.1, one_mul]
    rfl
  have hcq : phiCq k = casimirMap (k := k) (casimir k) := by
    unfold phiCq casimirMap
    rw [hphiEF_eq, ← add_mul, ← smul_add,
      show coshMinusOneOverH2 (k := k) (H' k - 1) +
           ((PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • casimir k) ^ (n / 2 + 1) else 0) -
            coshMinusOneOverH2 (k := k) (H' k - 1)) =
           PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • casimir k) ^ (n / 2 + 1) else 0 by abel]
    congr 1; ext n
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · simp only [if_pos hn, smul_pow, smul_smul]; congr 1
      rw [show (4 : k) ^ (n / 2 + 1) = (2 : k) ^ (n + 2) by
        rw [show (4 : k) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (n / 2 + 1) = n + 2 by omega]]
      rw [show (2 : k) ^ (n + 2) = 2 * 2 ^ (n + 1) by ring]; ring
    · simp [if_neg hn]
  have hcoeff_g0 : PowerSeries.coeff 0 (gSeries (k := k) (H' k - 1) (casimir k)) = 1 := by
    unfold gSeries
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_inv_one _ hs20, map_one, mul_one]
    simp [numSeries]
  have hcoeff_g1 : PowerSeries.coeff 1 (gSeries (k := k) (H' k - 1) (casimir k)) = 0 := by
    unfold gSeries
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a _ * PowerSeries.coeff b _),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [numSeries, PowerSeries.coeff_map, coeff_zero_inv_one _ hs20, coeff_one_inv_even _ hs20 hs21]
  have hcoeff_phi : PowerSeries.coeff 0 (phiE k) = E' k ∧ PowerSeries.coeff 1 (phiE k) = 0 ∧
      PowerSeries.coeff 0 (phiF k) = F' k ∧ PowerSeries.coeff 1 (phiF k) = 0 ∧
      PowerSeries.coeff 0 (phiH k) = H' k ∧ PowerSeries.coeff 1 (phiH k) = 0 := by
    refine ⟨?_, ?_, by simp [phiF], by simp [phiF], by simp [phiH], by simp [phiH]⟩
    · unfold phiE; rw [PowerSeries.coeff_mul_C, hcoeff_g0, one_mul]
    · unfold phiE; rw [PowerSeries.coeff_mul_C, hcoeff_g1, zero_mul]
  have hcoeff_cm : PowerSeries.coeff 0 (casimirMap (k := k) (casimir k)) = casimir k ∧
      PowerSeries.coeff 1 (casimirMap (k := k) (casimir k)) = 0 := by
    constructor
    · unfold casimirMap
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_inv_one _ hs20, map_one, mul_one]
      norm_num
    · unfold casimirMap
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a _ * PowerSeries.coeff b _),
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [PowerSeries.coeff_map, coeff_zero_inv_one _ hs20, coeff_one_inv_even _ hs20 hs21]
  have hsurj : ∀ f : PowerSeries (Usl2 k), ∃ g : FreeAlgebra k (Fin 3),
      PowerSeries.coeff 0 (phiLift k g) = PowerSeries.coeff 0 f := by
    intro f
    obtain ⟨g, hg⟩ := RingQuot.mkAlgHom_surjective k (Sl2Rel k) (PowerSeries.coeff 0 f)
    refine ⟨g, ?_⟩
    have hcomp : ∀ x : FreeAlgebra k (Fin 3),
        PowerSeries.constantCoeff (phiLift k x) = RingQuot.mkAlgHom k (Sl2Rel k) x := by
      intro x
      induction x using FreeAlgebra.induction with
      | grade0 r => simp [phiLift, Algebra.algebraMap_eq_smul_one]
      | grade1 i =>
        fin_cases i
        · simp [phiLift, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff_phi.1, E']
        · simp [phiLift, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff_phi.2.2.1, F']
        · simp [phiLift, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff_phi.2.2.2.2.1, H']
      | mul a b iha ihb =>
        rw [map_mul, map_mul, map_mul, iha, ihb]
      | add a b iha ihb =>
        rw [map_add, map_add, map_add, iha, ihb]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hcomp g, hg]
  exact ⟨casimir_central k, casimir_alt k, sinhSq_eq_mul k, ⟨hs0, hs20⟩,
    fun R _ _ x c hxc => numSeries_mul k R x c hxc,
    hHE, hHF, hEF, hcoeff_phi, hcq, hcoeff_cm,
    isUnit_of_coeff_zero_one _ hcoeff_g0, hsurj⟩

end OMAMo179724Proof

theorem OMA.solution : type_of% @OMA.S_mo_179724.main :=
  fun k _ _ => OMAMo179724Proof.main_proof k
