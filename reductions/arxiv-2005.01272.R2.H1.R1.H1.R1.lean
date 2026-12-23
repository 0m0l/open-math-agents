import OMAReductions.R_arxiv_2005_01272_R2_H1_R1

namespace OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1

open OMA.S_arxiv_2005_01272 PowerSeries Finset

def H1 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℚ) ^ r
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  D P = S 1 * P ∧
  (12 : ℚ) • D E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • D E4 = E2 * E4 - E6 ∧ (2 : ℚ) • D E6 = E2 * E6 - E4 ^ 2 ∧
  1 + (480 : ℚ) • S 7 = E4 ^ 2 ∧ 1 - (264 : ℚ) • S 9 = E4 * E6 ∧
  (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • S 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 ∧
  1 - (24 : ℚ) • S 13 = E4 ^ 2 * E6 ∧
  P ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • X

def H2 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℚ) ^ r
  let e : ℚ → PowerSeries ℚ := fun c => mk fun k => c ^ k / (k.factorial : ℚ)
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let eu : PowerSeries ℚ := Ring.inverse P
  let em : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := map C
  let qp : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := fun a =>
    mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  let inv1 : PowerSeries ℚ → ℕ → PowerSeries (PowerSeries ℚ) := fun a m =>
    mk fun n => if m ∣ n then a ^ (n / m) else 0
  let lam : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := fun a =>
    mk fun n => ∑ m ∈ Icc 1 n, coeff n (C a * X ^ m * inv1 a m)
  let Du : PowerSeries (PowerSeries ℚ) → PowerSeries (PowerSeries ℚ) := fun f =>
    mk fun n => mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (coeff n f)
  let cU : ℕ → PowerSeries (PowerSeries ℚ) → PowerSeries ℚ := fun k f => mk fun n => coeff k (coeff n f)
  let R : PowerSeries (PowerSeries ℚ) := mk fun n => ∑ p : Nat.Partition n, e (rank p : ℚ)
  let Cu : PowerSeries (PowerSeries ℚ) := (mk fun n => ∑ p : Nat.Partition n, e (crank p : ℚ)) + (C (e 1) - 1) * X
  let Mw : ℚ → PowerSeries (PowerSeries ℚ) := fun s =>
    mk fun n => ∑ p : Nat.Partition n, ((numOnes p : ℕ) : PowerSeries ℚ) * e (s * (crank p : ℚ))
  let qU := qp (e 1) * qp (e (-1))
  qU * Cu = em eu ∧
  qU * (Mw 1 - Mw (-1)) = em eu * (lam (e (-1)) - lam (e 1)) ∧
  (∀ a : ℕ, cU (2 * a + 1) R = 0) ∧
  Du qU = -qU * (lam (e 1) - lam (e (-1))) ∧
  (∀ k : ℕ, cU k (lam (e 1) - lam (e (-1))) = if Odd k then ((2 : ℚ) / (k.factorial : ℚ)) • S k else 0) ∧
  cU 0 qU = eu ^ 2

def H3 : Prop :=
  let e : ℚ → PowerSeries ℚ := fun c => mk fun k => c ^ k / (k.factorial : ℚ)
  let S1 : PowerSeries ℚ := mk fun n => if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℚ) ^ 1
  let E2 : PowerSeries ℚ := 1 - (24 : ℚ) • S1
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let eu : PowerSeries ℚ := Ring.inverse P
  let em : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := map C
  let qp : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := fun a =>
    mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  let qU := qp (e 1) * qp (e (-1))
  let inv1 : PowerSeries ℚ → ℕ → PowerSeries (PowerSeries ℚ) := fun a m =>
    mk fun n => if m ∣ n then a ^ (n / m) else 0
  let H0 : PowerSeries (PowerSeries ℚ) := mk fun k => ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2),
    if n = 0 then 0 else if 0 < n then
      coeff k (C (if Even n then (1 : PowerSeries ℚ) else -1) * X ^ ((n * (3 * n + 1) / 2 + n).toNat) * inv1 (e 1) n.toNat)
    else -coeff k (C ((if Even n then (1 : PowerSeries ℚ) else -1) * e (-1)) * X ^ ((n * (3 * n + 1) / 2).toNat) * inv1 (e (-1)) (-n).toNat)
  let Dq : PowerSeries (PowerSeries ℚ) → PowerSeries (PowerSeries ℚ) := fun f => mk fun n => (n : PowerSeries ℚ) * coeff n f
  let Du : PowerSeries (PowerSeries ℚ) → PowerSeries (PowerSeries ℚ) := fun f => mk fun n => mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (coeff n f)
  qU ^ 3 * (C ((1 - e 1) ^ 3) * ((1 / 2 : ℚ) • ((6 : ℚ) • Dq H0 + Du (Du H0) + (3 : ℚ) • Du H0 + (9 / 4 : ℚ) • H0) -
      (1 / 8 : ℚ) • (em E2 * H0)) -
    (1 / 8 : ℚ) • (em E2 * C ((1 - e 1) ^ 2)) +
    C ((1 / 8 : ℚ) • ((9 : PowerSeries ℚ) - (2 : ℚ) • e 1 + e 1 ^ 2))) = em (eu ^ 6)

def H4 : Prop :=
  let e : ℚ → PowerSeries ℚ := fun c => mk fun k => c ^ k / (k.factorial : ℚ)
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let eu : PowerSeries ℚ := Ring.inverse P
  let em : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := map C
  let inv1 : PowerSeries ℚ → ℕ → PowerSeries (PowerSeries ℚ) := fun a m =>
    mk fun n => if m ∣ n then a ^ (n / m) else 0
  let H0 : PowerSeries (PowerSeries ℚ) := mk fun k => ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2),
    if n = 0 then 0 else if 0 < n then
      coeff k (C (if Even n then (1 : PowerSeries ℚ) else -1) * X ^ ((n * (3 * n + 1) / 2 + n).toNat) * inv1 (e 1) n.toNat)
    else -coeff k (C ((if Even n then (1 : PowerSeries ℚ) else -1) * e (-1)) * X ^ ((n * (3 * n + 1) / 2).toNat) * inv1 (e (-1)) (-n).toNat)
  let R : PowerSeries (PowerSeries ℚ) := mk fun n => ∑ p : Nat.Partition n, e (rank p : ℚ)
  C (e 1) * (1 + C (1 - e 1) * H0) = em eu * (R - C (1 - e 1))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2005_01272_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℚ) ^ r
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let eu : PowerSeries ℚ := Ring.inverse P
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  let M : ℕ → PowerSeries ℚ := fun a =>
    if a = 0 then P else mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)
  let N : ℕ → PowerSeries ℚ := fun a => mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)
  let e : ℚ → PowerSeries ℚ := fun c => mk fun k => c ^ k / (k.factorial : ℚ)
  let em : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ) := map C
  let qp : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := fun a =>
    mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  let inv1 : PowerSeries ℚ → ℕ → PowerSeries (PowerSeries ℚ) := fun a m =>
    mk fun n => if m ∣ n then a ^ (n / m) else 0
  let lam : PowerSeries ℚ → PowerSeries (PowerSeries ℚ) := fun a =>
    mk fun n => ∑ m ∈ Icc 1 n, coeff n (C a * X ^ m * inv1 a m)
  let Dq : PowerSeries (PowerSeries ℚ) → PowerSeries (PowerSeries ℚ) := fun f => mk fun n => (n : PowerSeries ℚ) * coeff n f
  let Du : PowerSeries (PowerSeries ℚ) → PowerSeries (PowerSeries ℚ) := fun f =>
    mk fun n => mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (coeff n f)
  let cU : ℕ → PowerSeries (PowerSeries ℚ) → PowerSeries ℚ := fun k f => mk fun n => coeff k (coeff n f)
  let R : PowerSeries (PowerSeries ℚ) := mk fun n => ∑ p : Nat.Partition n, e (rank p : ℚ)
  let Cu : PowerSeries (PowerSeries ℚ) := (mk fun n => ∑ p : Nat.Partition n, e (crank p : ℚ)) + (C (e 1) - 1) * X
  let Mw : ℚ → PowerSeries (PowerSeries ℚ) := fun s =>
    mk fun n => ∑ p : Nat.Partition n, ((numOnes p : ℕ) : PowerSeries ℚ) * e (s * (crank p : ℚ))
  let qU := qp (e 1) * qp (e (-1))
  let H0 : PowerSeries (PowerSeries ℚ) := mk fun k => ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2),
    if n = 0 then 0 else if 0 < n then
      coeff k (C (if Even n then (1 : PowerSeries ℚ) else -1) * X ^ ((n * (3 * n + 1) / 2 + n).toNat) * inv1 (e 1) n.toNat)
    else -coeff k (C ((if Even n then (1 : PowerSeries ℚ) else -1) * e (-1)) * X ^ ((n * (3 * n + 1) / 2).toNat) * inv1 (e (-1)) (-n).toNat)
  rcases h1 with ⟨hDP, hE2, hE4, hE6, hE8, hE10, hE12, hE14, hDel⟩
  rcases h2 with ⟨hqCu, hqMw, hR_odd, hDqU, hlam_sub, hqU0⟩
  change D P = S 1 * P at hDP
  change qU * Cu = em eu at hqCu
  change qU * (Mw 1 - Mw (-1)) = em eu * (lam (e (-1)) - lam (e 1)) at hqMw
  change ∀ a : ℕ, cU (2 * a + 1) R = 0 at hR_odd
  change Du qU = -qU * (lam (e 1) - lam (e (-1))) at hDqU
  change ∀ k : ℕ, cU k (lam (e 1) - lam (e (-1))) = if Odd k then ((2 : ℚ) / (k.factorial : ℚ)) • S k else 0 at hlam_sub
  change cU 0 qU = eu ^ 2 at hqU0
  change qU ^ 3 * (C ((1 - e 1) ^ 3) * ((1 / 2 : ℚ) • ((6 : ℚ) • Dq H0 + Du (Du H0) + (3 : ℚ) • Du H0 + (9 / 4 : ℚ) • H0) -
      (1 / 8 : ℚ) • (em E2 * H0)) -
    (1 / 8 : ℚ) • (em E2 * C ((1 - e 1) ^ 2)) +
    C ((1 / 8 : ℚ) • ((9 : PowerSeries ℚ) - (2 : ℚ) • e 1 + e 1 ^ 2))) = em (eu ^ 6) at h3
  change C (e 1) * (1 + C (1 - e 1) * H0) = em eu * (R - C (1 - e 1)) at h4
  -- Basic helpers
  have hPunit : IsUnit P := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [P]; rw [coeff_mk]
    have h0 : Fintype.card (Nat.Partition 0) = 1 := by decide
    rw [h0, Nat.cast_one]; exact isUnit_one
  have heuP : eu * P = 1 := Ring.inverse_mul_cancel P hPunit
  have hPeu : P * eu = 1 := mul_comm eu P ▸ heuP
  have hqU_unit : IsUnit qU := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    have hqp0 : ∀ a : PowerSeries ℚ, constantCoeff (qp a) = 1 := fun a => by
      rw [← coeff_zero_eq_constantCoeff]; dsimp only [qp]; rw [coeff_mk, range_one, prod_singleton]
      simp
    dsimp only [qU]; rw [map_mul, hqp0, hqp0, mul_one]; exact isUnit_one
  have hcoeff_mul : ∀ {K : Type} [CommRing K] (f g : PowerSeries K) (n : ℕ),
      coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := fun f g n => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  have he_zero : e 0 = 1 := by
    ext k; dsimp only [e]; rw [coeff_mk, coeff_one]
    cases k with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  have he_add : ∀ a b : ℚ, e a * e b = e (a + b) := fun a b => by
    ext k; rw [hcoeff_mul]; dsimp only [e]; simp_rw [coeff_mk]
    have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hbin := add_pow a b k
    have hsum : ∑ i ∈ range (k + 1), (a ^ i / (i.factorial : ℚ)) * (b ^ (k - i) / ((k - i).factorial : ℚ)) =
        (∑ i ∈ range (k + 1), a ^ i * b ^ (k - i) * (k.choose i : ℚ)) / (k.factorial : ℚ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ k := Nat.le_of_lt_succ (mem_range.1 hi)
      have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hf1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      have hf2 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - i))
      field_simp [hf1, hf2, hfac]; linear_combination -a ^ i * b ^ (k - i) * hch
    rw [hsum, ← hbin]
  have hDq_add : ∀ F G, Dq (F + G) = Dq F + Dq G := fun F G => by ext n; dsimp only [Dq]; simp [mul_add]
  have hDq_sub : ∀ F G, Dq (F - G) = Dq F - Dq G := fun F G => by ext n; dsimp only [Dq]; simp [mul_sub]
  have hDq_C : ∀ p : PowerSeries ℚ, Dq (C p) = 0 := fun p => by
    ext n; dsimp only [Dq]; rw [coeff_mk, coeff_C]; split_ifs with h <;> simp [h]
  have hDq_mul : ∀ F G, Dq (F * G) = Dq F * G + F * Dq G := fun F G => by
    apply PowerSeries.ext; intro n
    have hDqc : ∀ H m, coeff m (Dq H) = (m : PowerSeries ℚ) * coeff m H := fun H m => coeff_mk m _
    rw [hDqc, map_add, hcoeff_mul (K := PowerSeries ℚ) F G n, hcoeff_mul (K := PowerSeries ℚ) (Dq F) G n,
      hcoeff_mul (K := PowerSeries ℚ) F (Dq G) n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.1 hi)
    rw [hDqc, hDqc]
    have hc : (n : PowerSeries ℚ) = (i : PowerSeries ℚ) + ((n - i : ℕ) : PowerSeries ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hle]
    rw [hc]; ring
  have hDu_add : ∀ F G, Du (F + G) = Du F + Du G := fun F G => by
    ext n k; dsimp only [Du]; simp [mul_add]
  have hDu_sub : ∀ F G, Du (F - G) = Du F - Du G := fun F G => by
    ext n k; dsimp only [Du]; simp [mul_sub]
  have hDu_em : ∀ f : PowerSeries ℚ, Du (em f) = 0 := fun f => by
    ext n k; dsimp only [Du, em]; simp [coeff_map]
  have hDu_mul : ∀ F G, Du (F * G) = Du F * G + F * Du G := fun F G => by
    have hd_mul : ∀ p q : PowerSeries ℚ,
        (mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (p * q)) =
        (mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) p) * q + p * (mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) q) := fun p q => by
      ext k; rw [coeff_mk, map_add, hcoeff_mul, hcoeff_mul, hcoeff_mul]
      have hL : ((k + 1 : ℕ) : ℚ) * ∑ i ∈ range (k + 2), coeff i p * coeff (k + 1 - i) q =
          ∑ i ∈ range (k + 2), ((i : ℚ) * coeff i p * coeff (k + 1 - i) q +
            coeff i p * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) q)) := by
        rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
        have hle : i ≤ k + 1 := Nat.le_of_lt_succ (mem_range.1 hi)
        have hc : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
          exact_mod_cast (Nat.add_sub_of_le hle).symm
        rw [hc]; ring
      rw [hL, sum_add_distrib]
      have h1 : ∑ i ∈ range (k + 2), (i : ℚ) * coeff i p * coeff (k + 1 - i) q =
          ∑ i ∈ range (k + 1), coeff i (mk fun j => ((j + 1 : ℕ) : ℚ) * coeff (j + 1) p) * coeff (k - i) q := by
        rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
        refine sum_congr rfl fun i _ => ?_; rw [coeff_mk, Nat.succ_sub_succ]
      have h2 : ∑ i ∈ range (k + 2), coeff i p * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) q) =
          ∑ i ∈ range (k + 1), coeff i p * coeff (k - i) (mk fun j => ((j + 1 : ℕ) : ℚ) * coeff (j + 1) q) := by
        rw [sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun i hi => ?_
        have hlt : i ≤ k := Nat.le_of_lt_succ (mem_range.1 hi)
        rw [coeff_mk, show k + 1 - i = (k - i) + 1 by omega]
      rw [h1, h2]
    ext n; dsimp only [Du]; rw [coeff_mk, map_add, hcoeff_mul, hcoeff_mul, hcoeff_mul]
    have hsum : (mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (∑ i ∈ range (n + 1), coeff i F * coeff (n - i) G)) =
        ∑ i ∈ range (n + 1), (mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (coeff i F * coeff (n - i) G)) := by
      ext k; simp [coeff_mk, map_sum, mul_sum]
    rw [hsum]; simp_rw [hd_mul, coeff_mk]; rw [sum_add_distrib]
  have hcU_add : ∀ k F G, cU k (F + G) = cU k F + cU k G := fun k F G => by ext n; dsimp only [cU]; simp
  have hcU_sub : ∀ k F G, cU k (F - G) = cU k F - cU k G := fun k F G => by ext n; dsimp only [cU]; simp
  have hcU_neg : ∀ k F, cU k (-F) = -cU k F := fun k F => by ext n; dsimp only [cU]; simp
  have hqsm : ∀ (c : ℚ) (F : PowerSeries (PowerSeries ℚ)) (n : ℕ), coeff n (c • F) = c • coeff n F := fun _ _ _ => rfl
  have hcU_smul : ∀ k (c : ℚ) F, cU k (c • F) = c • cU k F := fun k c F => by
    ext n; dsimp only [cU]; rw [coeff_mk, hqsm, map_smul, map_smul, coeff_mk]
  have hcU_mul : ∀ k F G, cU k (F * G) = ∑ i ∈ range (k + 1), cU i F * cU (k - i) G := fun k F G => by
    ext n; dsimp only [cU]; rw [coeff_mk, map_sum, hcoeff_mul, map_sum]
    simp_rw [hcoeff_mul, coeff_mk]; rw [sum_comm]
  have hcU_em : ∀ k f, cU k (em f) = if k = 0 then f else 0 := fun k f => by
    ext n; dsimp only [cU, em]; rw [coeff_mk, coeff_map, coeff_C]; split_ifs <;> simp
  have hcU_C : ∀ k p, cU k (C p) = C (coeff k p) := fun k p => by
    ext n; dsimp only [cU]; rw [coeff_mk, coeff_C, coeff_C]; split_ifs <;> simp
  have hcU_Dq : ∀ k F, cU k (Dq F) = D (cU k F) := fun k F => by
    ext n; dsimp only [cU, Dq, D]; rw [coeff_mk, coeff_mk, coeff_mk, coeff_mk]
    rw [show (n : PowerSeries ℚ) = C (n : ℚ) by rw [map_natCast], coeff_C_mul]
  have hcU_Du : ∀ k F, cU k (Du F) = ((k + 1 : ℕ) : ℚ) • cU (k + 1) F := fun k F => by
    ext n; dsimp only [cU, Du]; simp [coeff_mk]
  have hDu_e : ∀ c : ℚ, Du (C (e c)) = (c : ℚ) • C (e c) := fun c => by
    ext n k; dsimp only [Du, e]; rw [coeff_mk, coeff_mk, coeff_C]
    have hsc : coeff k (coeff n ((c : ℚ) • C (mk fun j => c ^ j / (j.factorial : ℚ)))) =
        c * coeff k (coeff n (C (mk fun j => c ^ j / (j.factorial : ℚ)))) := by
      rw [hqsm, map_smul, smul_eq_mul]
    rw [hsc, coeff_C]
    split_ifs with h
    · rw [coeff_mk, coeff_mk, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hk1]
    · simp
  have hCsm : ∀ (c : ℚ) (p : PowerSeries ℚ), C (c • p) = c • C p := fun c p => by
    ext n; rw [hqsm, coeff_C, coeff_C]; split_ifs <;> simp
  -- Step 1: Derive `cU (2*a+1) Cu = 0` and `crankMoment_rec` and `Mω_odd_moment`!
  have hCu_odd : ∀ a : ℕ, cU (2 * a + 1) Cu = 0 := by
    have hq_odd : ∀ k : ℕ, cU (2 * k + 1) qU = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        have hd := congrArg (cU (2 * k)) hDqU
        rw [hcU_Du, hcU_mul (2 * k) (-qU)] at hd
        have hsum0 : ∑ i ∈ range (2 * k + 1), cU i (-qU) * cU (2 * k - i) (lam (e 1) - lam (e (-1))) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [hlam_sub]
          split_ifs with hodd
          · rcases hodd with ⟨t, ht⟩
            have hlt : k - 1 - t < k := by omega
            have hi' : i = 2 * (k - 1 - t) + 1 := by omega
            rw [hi', hcU_neg, ih _ hlt, neg_zero, zero_mul]
          · rw [mul_zero]
        rw [hsum0] at hd
        have hne : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (smul_eq_zero.1 hd).resolve_left hne
    intro a; induction a using Nat.strong_induction_on with
    | h a ih =>
      have hc := congrArg (cU (2 * a + 1)) hqCu
      rw [hcU_mul, hcU_em, if_neg (by omega), sum_range_succ'] at hc
      have hrest : ∑ x ∈ range (2 * a + 1), cU (x + 1) qU * cU (2 * a + 1 - (x + 1)) Cu = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx' : x < 2 * a + 1 := mem_range.1 hx
        rcases Nat.even_or_odd x with ⟨t, hx2⟩ | ⟨t, hx2⟩
        · rw [show x + 1 = 2 * t + 1 by omega, hq_odd t, zero_mul]
        · have hlt : a - 1 - t < a := by omega
          rw [show 2 * a + 1 - (x + 1) = 2 * (a - 1 - t) + 1 by omega, ih _ hlt, mul_zero]
      rw [hrest, zero_add, hqU0, Nat.sub_zero] at hc
      have hm := congrArg (P ^ 2 * ·) hc
      rw [mul_zero, ← mul_assoc, ← mul_pow, hPeu, one_pow, one_mul] at hm
      exact hm
  have hM_eq_Cu : ∀ a : ℕ, M a = ((2 * a).factorial : ℚ) • cU (2 * a) Cu := fun a => by
    cases a with
    | zero =>
      dsimp only [M]; rw [if_pos rfl, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, one_smul]
      have hc := congrArg (cU 0) hqCu
      rw [hcU_mul, range_one, sum_singleton, Nat.sub_zero, hqU0, hcU_em, if_pos rfl] at hc
      have hm := congrArg (P ^ 2 * ·) hc
      rw [← mul_assoc, ← mul_pow, hPeu, one_pow, one_mul,
        show P ^ 2 * eu = P * (P * eu) by ring, hPeu, mul_one] at hm
      exact hm.symm
    | succ m =>
      have ha : 1 ≤ m + 1 := Nat.succ_pos m
      have hcr := congrArg Du hqCu
      rw [hDu_mul, hDqU, hDu_em] at hcr
      have hprod : qU * (Mw 1 - Mw (-1)) = qU * (-Du Cu) := by
        rw [hqMw, ← hqCu]
        have h0 : qU * Cu * (lam (e (-1)) - lam (e 1)) + qU * Du Cu = 0 := by
          calc qU * Cu * (lam (e (-1)) - lam (e 1)) + qU * Du Cu
              = -qU * (lam (e 1) - lam (e (-1))) * Cu + qU * Du Cu := by ring
            _ = 0 := hcr
        calc qU * Cu * (lam (e (-1)) - lam (e 1))
            = (qU * Cu * (lam (e (-1)) - lam (e 1)) + qU * Du Cu) - qU * Du Cu := by ring
          _ = qU * (-Du Cu) := by rw [h0, zero_sub, mul_neg]
      rcases hqU_unit with ⟨u, hu⟩
      rw [← hu] at hprod
      have hMd := congrArg (((u⁻¹ : (PowerSeries (PowerSeries ℚ))ˣ) : PowerSeries (PowerSeries ℚ)) * ·) hprod
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at hMd
      ext n
      have hc := congrArg (fun F => coeff n (cU (2 * (m + 1) - 1) F)) hMd
      rw [hcU_sub, hcU_neg, hcU_Du, show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega,
        map_sub, map_neg, map_smul, smul_eq_mul] at hc
      have hM1 : coeff n (cU (2 * (m + 1) - 1) (Mw 1)) =
          ∑ p : Nat.Partition n, (numOnes p : ℚ) * ((crank p : ℚ) ^ (2 * (m + 1) - 1) / ((2 * (m + 1) - 1).factorial : ℚ)) := by
        dsimp only [cU, Mw, e]; rw [coeff_mk, coeff_mk, map_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [show ((numOnes p : ℕ) : PowerSeries ℚ) = C (numOnes p : ℚ) by rw [map_natCast],
          coeff_C_mul, coeff_mk, one_mul]
      have hM2 : coeff n (cU (2 * (m + 1) - 1) (Mw (-1))) =
          -(∑ p : Nat.Partition n, (numOnes p : ℚ) * ((crank p : ℚ) ^ (2 * (m + 1) - 1) / ((2 * (m + 1) - 1).factorial : ℚ))) := by
        dsimp only [cU, Mw, e]; rw [coeff_mk, coeff_mk, map_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [show ((numOnes p : ℕ) : PowerSeries ℚ) = C (numOnes p : ℚ) by rw [map_natCast],
          coeff_C_mul, coeff_mk]
        have hodd : Odd (2 * (m + 1) - 1) := ⟨m, by omega⟩
        rw [show (-1 : ℚ) * (crank p : ℚ) = -(crank p : ℚ) by ring, hodd.neg_pow]; ring
      rw [hM1, hM2, sub_neg_eq_add] at hc
      have hm := congrArg (-((2 * (m + 1) - 1).factorial : ℚ) * ·) hc
      have hf : ((2 * (m + 1) - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfac : ((2 * (m + 1) - 1).factorial : ℚ) * ((2 * (m + 1) : ℕ) : ℚ) = ((2 * (m + 1)).factorial : ℚ) := by
        have : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.factorial_succ]
        rw [Nat.cast_mul, ← this]; push_cast; ring
      have hL : -((2 * (m + 1) - 1).factorial : ℚ) *
          ((∑ p : Nat.Partition n, (numOnes p : ℚ) * ((crank p : ℚ) ^ (2 * (m + 1) - 1) / ((2 * (m + 1) - 1).factorial : ℚ))) +
           ∑ p : Nat.Partition n, (numOnes p : ℚ) * ((crank p : ℚ) ^ (2 * (m + 1) - 1) / ((2 * (m + 1) - 1).factorial : ℚ))) =
          coeff n (M (m + 1)) := by
        dsimp only [M]; rw [if_neg (Nat.succ_ne_zero m), coeff_mk, ← two_mul, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_; field_simp [hf]
      have hR : -((2 * (m + 1) - 1).factorial : ℚ) * -(((2 * (m + 1) : ℕ) : ℚ) * coeff n (cU (2 * (m + 1)) Cu)) =
          coeff n (((2 * (m + 1)).factorial : ℚ) • cU (2 * (m + 1)) Cu) := by
        rw [map_smul, smul_eq_mul, neg_mul_neg, ← mul_assoc, hfac]
      rw [hL, hR] at hm; exact hm
  have hM_rec : ∀ a, 1 ≤ a → M a = (2 : ℚ) • ∑ j ∈ Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (S (2 * j - 1) * M (a - j)) := by
    intro a ha
    have hcr := congrArg Du hqCu
    rw [hDu_mul, hDqU, hDu_em] at hcr
    rcases hqU_unit with ⟨u, hu⟩
    have hC' : Du Cu = (lam (e 1) - lam (e (-1))) * Cu := by
      have heq : qU * Du Cu = qU * ((lam (e 1) - lam (e (-1))) * Cu) := by
        have h0 : qU * Du Cu - qU * ((lam (e 1) - lam (e (-1))) * Cu) = 0 := by
          calc qU * Du Cu - qU * ((lam (e 1) - lam (e (-1))) * Cu)
              = -qU * (lam (e 1) - lam (e (-1))) * Cu + qU * Du Cu := by ring
            _ = 0 := hcr
        exact sub_eq_zero.1 h0
      rw [← hu] at heq
      have hm := congrArg (((u⁻¹ : (PowerSeries (PowerSeries ℚ))ˣ) : PowerSeries (PowerSeries ℚ)) * ·) heq
      rw [← mul_assoc, Units.inv_mul, one_mul, ← mul_assoc, Units.inv_mul, one_mul] at hm; exact hm
    have hc := congrArg (cU (2 * a - 1)) hC'
    rw [hcU_Du, show 2 * a - 1 + 1 = 2 * a by omega, hcU_mul] at hc
    have hmul := congrArg ((((2 * a - 1).factorial : ℚ)) • ·) hc
    rw [smul_smul, show ((2 * a - 1).factorial : ℚ) * ((2 * a : ℕ) : ℚ) = ((2 * a).factorial : ℚ) by
      have : 2 * a = (2 * a - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [Nat.cast_mul, ← this]; push_cast; ring, ← hM_eq_Cu a] at hmul
    rw [hmul, smul_sum, smul_sum]
    have hsplit : ∑ i ∈ range (2 * a),
        ((2 * a - 1).factorial : ℚ) • (cU i (lam (e 1) - lam (e (-1))) * cU (2 * a - 1 - i) Cu) =
        ∑ i ∈ (range (2 * a)).filter Odd,
        ((2 * a - 1).factorial : ℚ) • (cU i (lam (e 1) - lam (e (-1))) * cU (2 * a - 1 - i) Cu) := by
      symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
      rw [hlam_sub, if_neg (fun ho => hnot (mem_filter.2 ⟨hi, ho⟩)), zero_mul, smul_zero]
    rw [show 2 * a - 1 + 1 = 2 * a by omega, hsplit]
    refine sum_bij (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_
    · intro i hi; rcases (mem_filter.1 hi).2 with ⟨t, rfl⟩
      have := mem_range.1 (mem_filter.1 hi).1; exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases (mem_filter.1 hi₁).2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hi₂).2 with ⟨t₂, rfl⟩; omega
    · intro j hj; have hj' := mem_Icc.1 hj
      exact ⟨2 * j - 1, mem_filter.2 ⟨mem_range.2 (by omega), ⟨j - 1, by omega⟩⟩, by omega⟩
    · intro i hi; rcases (mem_filter.1 hi).2 with ⟨t, rfl⟩
      have hlt : 2 * t + 1 < 2 * a := mem_range.1 (mem_filter.1 hi).1
      rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
        show 2 * a - 1 - (2 * t + 1) = 2 * (a - (t + 1)) by omega,
        hlam_sub, if_pos ⟨t, rfl⟩, hM_eq_Cu (a - (t + 1))]
      have hch : (((2 * a - 1).choose (2 * t + 1) : ℚ)) * ((2 * t + 1).factorial : ℚ) * ((2 * (a - (t + 1))).factorial : ℚ) =
          ((2 * a - 1).factorial : ℚ) := by
        rw [show 2 * (a - (t + 1)) = 2 * a - 1 - (2 * t + 1) by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * t + 1 ≤ 2 * a - 1)
      have hf1 : ((2 * t + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1; field_simp [hf1]; linarith
  -- Step 2: Derive `atkin_garvan_pde` from `h3` + `h4` + `hqCu` + `hDP`!
  have hclean :
      C ((1 - e 1) ^ 3) *
        ((1 / 2 : ℚ) • ((6 : ℚ) • Dq H0 + Du (Du H0) + (3 : ℚ) • Du H0 + (9 / 4 : ℚ) • H0) -
          (1 / 8 : ℚ) • (em E2 * H0)) -
      (1 / 8 : ℚ) • (em E2 * C ((1 - e 1) ^ 2)) +
      C ((1 / 8 : ℚ) • ((9 : PowerSeries ℚ) - (2 : ℚ) • e 1 + e 1 ^ 2)) =
      em (eu ^ 3) * Cu ^ 3 := by
    have hrhs : em (eu ^ 6) = qU ^ 3 * (em (eu ^ 3) * Cu ^ 3) := by
      have h1 : em (eu ^ 6) = em (eu ^ 3) * (em eu) ^ 3 := by
        rw [← map_pow, ← map_mul]; congr 1; ring
      rw [h1, ← hqCu, mul_pow]; ring
    rw [hrhs] at h3
    exact (hqU_unit.pow 3).mul_left_cancel h3
  have hdeu : D eu = -S 1 * eu := by
    have hd := congrArg D heuP
    have hD_mul : ∀ f g, D (f * g) = D f * g + f * D g := fun f g => by
      ext n; dsimp only [D]; rw [coeff_mk, map_add, hcoeff_mul, hcoeff_mul, hcoeff_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.1 hi)
      rw [coeff_mk, coeff_mk]
      have hc : (n : ℚ) = (i : ℚ) + ((n - i : ℕ) : ℚ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
      rw [hc]; ring
    have hD1 : D 1 = 0 := by ext n; dsimp only [D]; rw [coeff_mk, coeff_one]; split_ifs with h <;> simp [h]
    rw [hD_mul, hD1, hDP] at hd
    have hm := congrArg (· * eu) hd
    rw [zero_mul, add_mul] at hm
    have h1' : D eu * P * eu = D eu := by
      calc D eu * P * eu = D eu * (P * eu) := by ring
        _ = D eu := by rw [hPeu, mul_one]
    have h2' : eu * (S 1 * P) * eu = S 1 * eu := by
      calc eu * (S 1 * P) * eu = S 1 * eu * (P * eu) := by ring
        _ = S 1 * eu := by rw [hPeu, mul_one]
    rw [h1', h2'] at hm
    have := eq_neg_of_add_eq_zero_left hm; simpa [neg_mul] using this
  have hofN : ∀ (n : ℕ) [n.AtLeastTwo] (X : PowerSeries (PowerSeries ℚ)),
      (OfNat.ofNat n : ℚ) • X = (OfNat.ofNat n : PowerSeries (PowerSeries ℚ)) * X := fun n _ X => by
    rw [show (OfNat.ofNat n : ℚ) = (n : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl
  have hmul4 : ∀ A B : PowerSeries (PowerSeries ℚ), (4 : ℚ) • A = (4 : ℚ) • B → A = B := fun A B h => by
    have := congrArg ((1 / 4 : ℚ) • ·) h; simpa [smul_smul] using this
  have hem_smul : ∀ (c : ℚ) (f : PowerSeries ℚ), em (c • f) = c • em f := fun c f => by
    ext n k; dsimp only [em]
    have h1 : coeff n (c • map C f) = c • coeff n (map C f) := rfl
    have h2 : coeff k (c • C (coeff n f)) = c * coeff k (C (coeff n f)) := rfl
    rw [coeff_map, h1, coeff_map, h2, show C (coeff n (c • f)) = C (c * coeff n f) from rfl,
      coeff_C, coeff_C]; split_ifs <;> simp
  have hd_eu : (6 : ℚ) • Dq (em eu) = ((1 / 4 : ℚ) • em E2 - (1 / 4 : ℚ) • (1 : PowerSeries (PowerSeries ℚ))) * em eu := by
    have hcomm : Dq (em eu) = em (D eu) := by
      ext n k; dsimp only [Dq, D, em]
      rw [coeff_mk, coeff_map, coeff_map, coeff_mk, show (n : PowerSeries ℚ) = C (n : ℚ) by rw [map_natCast],
        coeff_C_mul, coeff_C, coeff_C]; split_ifs <;> simp
    rw [hcomm, hdeu]
    have h1' : (6 : ℚ) • (-S 1 * eu) = ((1 / 4 : ℚ) • E2 - (1 / 4 : ℚ) • (1 : PowerSeries ℚ)) * eu := by
      dsimp only [E2]; simp only [smul_sub, sub_mul, smul_mul_assoc, one_mul, neg_mul, smul_smul]; module
    have h2' := congrArg em h1'
    simpa only [hem_smul, map_mul, map_sub, map_one] using h2'
  let z := C (e 1)
  let omz := 1 - z
  have hz_d : Du z = z := by dsimp only [z]; rw [hDu_e 1, one_smul]
  have hd1 : Du (1 : PowerSeries (PowerSeries ℚ)) = 0 := by
    rw [← map_one em, hDu_em]
  have homz_d : Du omz = -z := by dsimp only [omz]; rw [hDu_sub, hd1, hz_d, zero_sub]
  have hH0_R' : z * omz * H0 = em eu * R - em eu * omz - z := by
    have h1' : C (1 - e 1) = omz := by rw [map_sub, map_one]
    rw [h1'] at h4
    calc z * omz * H0 = z * (1 + omz * H0) - z := by ring
      _ = em eu * (R - omz) - z := by rw [h4]
      _ = em eu * R - em eu * omz - z := by ring
  have hq_H : z * omz * ((6 : ℚ) • Dq H0) =
      ((1 / 4 : ℚ) • em E2 - (1 / 4 : ℚ) • 1) * em eu * (R - omz) + em eu * ((6 : ℚ) • Dq R) := by
    have h := congrArg (fun X => (6 : ℚ) • Dq X) hH0_R'
    have hdz : Dq z = 0 := hDq_C _
    have hdom : Dq omz = 0 := by rw [show omz = C (1 - e 1) by rw [map_sub, map_one]]; exact hDq_C _
    rw [hDq_mul, hDq_mul, hdz, hdom, zero_mul, mul_zero, add_zero, zero_mul, zero_add,
      hDq_sub, hDq_sub, hDq_mul, hDq_mul, hdz, hdom, mul_zero, add_zero, sub_zero,
      smul_sub, smul_add, ← mul_smul_comm, ← smul_mul_assoc (6 : ℚ) (Dq (em eu)) R,
      ← smul_mul_assoc (6 : ℚ) (Dq (em eu)) omz, hd_eu, ← mul_smul_comm (6 : ℚ) (em eu) (Dq R)] at h
    rw [h]; ring
  have hu1_H : z * omz * Du H0 + (z * omz - z ^ 2) * H0 = em eu * Du R + em eu * z - z := by
    have h := congrArg Du hH0_R'
    rw [hDu_mul, hDu_mul, hz_d, homz_d, hDu_sub, hDu_sub, hDu_mul, hDu_mul,
      hDu_em, homz_d, hz_d, zero_mul, zero_add, zero_mul, zero_add] at h
    calc z * omz * Du H0 + (z * omz - z ^ 2) * H0
        = (z * omz + z * -z) * H0 + z * omz * Du H0 := by ring
      _ = em eu * Du R - em eu * -z - z := h
      _ = em eu * Du R + em eu * z - z := by ring
  have hu2_H : z * omz * Du (Du H0) + (2 : ℚ) • ((z * omz - z ^ 2) * Du H0) + (z * omz - (3 : ℚ) • z ^ 2) * H0 =
      em eu * Du (Du R) + em eu * z - z := by
    have h := congrArg Du hu1_H
    have hd_zom : Du (z * omz) = z * omz - z ^ 2 := by rw [hDu_mul, hz_d, homz_d]; ring
    have hd_z2 : Du (z ^ 2) = (2 : ℚ) • z ^ 2 := by rw [sq, hDu_mul, hz_d, hofN]; ring
    rw [hDu_add, hDu_mul (z * omz), hd_zom, hDu_mul (z * omz - z ^ 2), hDu_sub, hd_zom, hd_z2,
      hDu_sub, hDu_add, hDu_mul, hDu_mul, hDu_em, hz_d, zero_mul, zero_add, zero_mul, zero_add] at h
    rw [← h]; simp only [hofN]; ring
  have h2z := congrArg (fun X => (2 : ℚ) • (z * X)) hclean
  have hLHS_final : (2 : ℚ) • (z * (C ((1 - e 1) ^ 3) *
      ((1 / 2 : ℚ) • ((6 : ℚ) • Dq H0 + Du (Du H0) + (3 : ℚ) • Du H0 + (9 / 4 : ℚ) • H0) -
        (1 / 8 : ℚ) • (em E2 * H0)) -
      (1 / 8 : ℚ) • (em E2 * C ((1 - e 1) ^ 2)) +
      C ((1 / 8 : ℚ) • ((9 : PowerSeries ℚ) - (2 : ℚ) • e 1 + e 1 ^ 2)))) =
      em eu * (omz ^ 2 * ((6 : ℚ) • Dq R + Du (Du R)) + (1 - z ^ 2) * Du R + (2 : ℚ) • (z * R)) := by
    have hC2 : C ((1 - e 1) ^ 2) = omz ^ 2 := by rw [map_pow, map_sub, map_one]
    have hC3 : C ((1 - e 1) ^ 3) = omz ^ 3 := by rw [map_pow, map_sub, map_one]
    have hC8 : C ((1 / 8 : ℚ) • ((9 : PowerSeries ℚ) - (2 : ℚ) • e 1 + e 1 ^ 2)) =
        (1 / 8 : ℚ) • ((9 : PowerSeries (PowerSeries ℚ)) - (2 : ℚ) • z + z ^ 2) := by
      rw [hCsm, map_add, map_sub, map_ofNat, hCsm, map_pow]
    rw [hC2, hC3, hC8]
    have hcomb_eq : (2 : ℚ) • (z * (omz ^ 3 * ((1 / 2 : ℚ) • ((6 : ℚ) • Dq H0 + Du (Du H0) + (3 : ℚ) • Du H0 + (9 / 4 : ℚ) • H0) -
          (1 / 8 : ℚ) • (em E2 * H0)) -
        (1 / 8 : ℚ) • (em E2 * omz ^ 2) +
        (1 / 8 : ℚ) • ((9 : PowerSeries (PowerSeries ℚ)) - (2 : ℚ) • z + z ^ 2))) =
        omz ^ 2 * (z * omz * ((6 : ℚ) • Dq H0) +
          (z * omz * Du (Du H0) + (2 : ℚ) • ((z * omz - z ^ 2) * Du H0) + (z * omz - (3 : ℚ) • z ^ 2) * H0)) +
        ((3 : ℚ) • omz ^ 2 - (2 : ℚ) • (omz * (omz - z))) * (z * omz * Du H0 + (z * omz - z ^ 2) * H0) +
        ((9 / 4 : ℚ) • omz ^ 2 - (1 / 4 : ℚ) • (em E2 * omz ^ 2) -
          omz * (omz - (3 : ℚ) • z) - ((3 : ℚ) • omz - (2 : ℚ) • (omz - z)) * (omz - z)) * (z * omz * H0) -
        (1 / 4 : ℚ) • (z * em E2 * omz ^ 2) +
        (1 / 4 : ℚ) • (z * ((9 : PowerSeries (PowerSeries ℚ)) - (2 : ℚ) • z + z ^ 2)) := by
      apply hmul4
      simp only [mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      norm_num; simp only [hofN]; ring
    rw [hcomb_eq, hq_H, hu2_H, hu1_H, hH0_R']
    dsimp only [omz]
    apply hmul4
    simp only [mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num; simp only [hofN]; ring
  rw [hLHS_final] at h2z
  let coshU : PowerSeries ℚ := (1 / 2 : ℚ) • (e 1 + e (-1))
  let sinhU : PowerSeries ℚ := (1 / 2 : ℚ) • (e 1 - e (-1))
  have hze : C (e (-1)) * z = 1 := by dsimp only [z]; rw [← map_mul, he_add, neg_add_cancel, he_zero, map_one]
  have hpde : (6 : ℚ) • (C (coshU - 1) * Dq R) + C (coshU - 1) * Du (Du R) - C sinhU * Du R + R = em (eu ^ 2) * Cu ^ 3 := by
    have hm := congrArg (fun X => (1 / 2 : ℚ) • (C (e (-1)) * em P * X)) h2z
    have heup : em P * em eu = 1 := by rw [← map_mul, hPeu, map_one]
    have heup3 : em P * em (eu ^ 3) = em (eu ^ 2) := by
      rw [← map_mul]; congr 1
      calc P * eu ^ 3 = (P * eu) * eu ^ 2 := by ring
        _ = eu ^ 2 := by rw [hPeu, one_mul]
    have hch : (1 / 2 : ℚ) • (C (e (-1)) * omz ^ 2) = C (coshU - 1) := by
      dsimp only [omz, z, coshU]; rw [← map_one C, ← map_sub, ← map_pow, ← map_mul, ← hCsm]; congr 1
      have h1' : e (-1) * e 1 = 1 := by rw [he_add, neg_add_cancel, he_zero]
      have h2' : e (-1) * (1 - e 1) ^ 2 = e 1 + e (-1) - 2 := by
        calc e (-1) * (1 - e 1) ^ 2 = e (-1) - 2 * (e (-1) * e 1) + (e (-1) * e 1) * e 1 := by ring
          _ = e (-1) - 2 * 1 + 1 * e 1 := by rw [h1']
          _ = e 1 + e (-1) - 2 := by ring
      rw [h2', smul_sub, show (2 : PowerSeries ℚ) = (2 : ℚ) • (1 : PowerSeries ℚ) by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]; ring, smul_smul]; norm_num
    have hsh : (1 / 2 : ℚ) • (C (e (-1)) * (1 - z ^ 2)) = -C sinhU := by
      dsimp only [z, sinhU]; rw [← map_pow, ← map_one C, ← map_sub, ← map_mul, ← hCsm, ← map_neg]; congr 1
      have h1' : e (-1) * e 1 = 1 := by rw [he_add, neg_add_cancel, he_zero]
      have h2' : e (-1) * (1 - e 1 ^ 2) = -(e 1 - e (-1)) := by
        calc e (-1) * (1 - e 1 ^ 2) = e (-1) - (e (-1) * e 1) * e 1 := by ring
          _ = e (-1) - 1 * e 1 := by rw [h1']
          _ = -(e 1 - e (-1)) := by ring
      rw [h2', smul_neg]
    have hL : (1 / 2 : ℚ) • (C (e (-1)) * em P *
        (em eu * (omz ^ 2 * ((6 : ℚ) • Dq R + Du (Du R)) + (1 - z ^ 2) * Du R + (2 : ℚ) • (z * R)))) =
        (6 : ℚ) • (C (coshU - 1) * Dq R) + C (coshU - 1) * Du (Du R) - C sinhU * Du R + R := by
      have hmid : (1 / 2 : ℚ) • (C (e (-1)) * em P *
          (em eu * (omz ^ 2 * ((6 : ℚ) • Dq R + Du (Du R)) + (1 - z ^ 2) * Du R + (2 : ℚ) • (z * R)))) =
          (em P * em eu) * (((1 / 2 : ℚ) • (C (e (-1)) * omz ^ 2)) * ((6 : ℚ) • Dq R + Du (Du R)) +
            ((1 / 2 : ℚ) • (C (e (-1)) * (1 - z ^ 2))) * Du R + (C (e (-1)) * z) * R) := by
        apply hmul4
        simp only [mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num; simp only [hofN]; ring
      rw [hmid, heup, one_mul, hch, hsh, hze, one_mul]; simp only [hofN]; ring
    have hR' : (1 / 2 : ℚ) • (C (e (-1)) * em P * ((2 : ℚ) • (z * (em (eu ^ 3) * Cu ^ 3)))) = em (eu ^ 2) * Cu ^ 3 := by
      have hmid : (1 / 2 : ℚ) • (C (e (-1)) * em P * ((2 : ℚ) • (z * (em (eu ^ 3) * Cu ^ 3)))) =
          (C (e (-1)) * z) * (em P * em (eu ^ 3)) * Cu ^ 3 := by
        rw [mul_smul_comm, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]; ring
      rw [hmid, hze, one_mul, heup3]
    rw [hL, hR'] at hm; exact hm
  -- Step 3: Extract `rankMoment_rec` from `hpde`!
  have hC3_eq : ∀ a : ℕ, ((2 * a).factorial : ℚ) • cU (2 * a) (em (eu ^ 2) * Cu ^ 3) =
      eu ^ 2 * ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
        (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
          (M i * M j * M (a - i - j)) := fun a => by
    have h0 : cU (2 * a) (em (eu ^ 2) * Cu ^ 3) = eu ^ 2 * cU (2 * a) (Cu ^ 3) := by
      rw [hcU_mul, sum_eq_single 0]
      · rw [hcU_em, if_pos rfl, Nat.sub_zero]
      · intro i _ hi; rw [hcU_em, if_neg hi, zero_mul]
      · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0
    rw [h0, ← mul_smul_comm]; congr 1
    rw [pow_succ, pow_succ, pow_one, hcU_mul, smul_sum]
    have houter : ∑ r ∈ range (2 * a + 1), ((2 * a).factorial : ℚ) • (cU r (Cu * Cu) * cU (2 * a - r) Cu) =
        ∑ k ∈ range (a + 1), ((2 * a).factorial : ℚ) • (cU (2 * k) (Cu * Cu) * cU (2 * (a - k)) Cu) := by
      have hsub : ∑ r ∈ range (2 * a + 1), ((2 * a).factorial : ℚ) • (cU r (Cu * Cu) * cU (2 * a - r) Cu) =
          ∑ r ∈ (range (2 * a + 1)).filter Even, ((2 * a).factorial : ℚ) • (cU r (Cu * Cu) * cU (2 * a - r) Cu) := by
        symm; refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
        rcases Nat.not_even_iff_odd.1 (fun he => hnot (mem_filter.2 ⟨hr, he⟩)) with ⟨t, rfl⟩
        have hlt : 2 * t + 1 ≤ 2 * a := Nat.le_of_lt_succ (mem_range.1 hr)
        rw [show 2 * a - (2 * t + 1) = 2 * (a - 1 - t) + 1 by omega, hCu_odd, mul_zero, smul_zero]
      rw [hsub]; refine sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
      · intro r hr; have := mem_range.1 (mem_filter.1 hr).1; exact mem_range.2 (by omega)
      · intro r₁ hr₁ r₂ hr₂ h; rcases (mem_filter.1 hr₁).2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hr₂).2 with ⟨t₂, rfl⟩; omega
      · intro k hk; have := mem_range.1 hk; exact ⟨2 * k, mem_filter.2 ⟨mem_range.2 (by omega), ⟨k, by omega⟩⟩, by omega⟩
      · intro r hr; rcases (mem_filter.1 hr).2 with ⟨t, rfl⟩
        rw [show (t + t) / 2 = t by omega, show t + t = 2 * t by omega, show 2 * a - 2 * t = 2 * (a - t) by omega]
    rw [houter]
    have hinner : ∀ k ∈ range (a + 1),
        ((2 * a).factorial : ℚ) • (cU (2 * k) (Cu * Cu) * cU (2 * (a - k)) Cu) =
        ∑ i ∈ range (k + 1),
          (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * (k - i)).factorial : ℚ) * ((2 * (a - k)).factorial : ℚ))) •
            (M i * M (k - i) * M (a - k)) := fun k _ => by
      rw [hcU_mul, sum_mul, smul_sum]
      have hsub : ∑ s ∈ range (2 * k + 1), ((2 * a).factorial : ℚ) • (cU s Cu * cU (2 * k - s) Cu * cU (2 * (a - k)) Cu) =
          ∑ s ∈ (range (2 * k + 1)).filter Even, ((2 * a).factorial : ℚ) • (cU s Cu * cU (2 * k - s) Cu * cU (2 * (a - k)) Cu) := by
        symm; refine sum_subset (filter_subset _ _) fun s hs hnot => ?_
        rcases Nat.not_even_iff_odd.1 (fun he => hnot (mem_filter.2 ⟨hs, he⟩)) with ⟨t, rfl⟩
        rw [hCu_odd, zero_mul, zero_mul, smul_zero]
      rw [hsub]; refine sum_bij (fun s _ => s / 2) ?_ ?_ ?_ ?_
      · intro s hs; have := mem_range.1 (mem_filter.1 hs).1; exact mem_range.2 (by omega)
      · intro s₁ hs₁ s₂ hs₂ h; rcases (mem_filter.1 hs₁).2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hs₂).2 with ⟨t₂, rfl⟩; omega
      · intro i hi; have := mem_range.1 hi; exact ⟨2 * i, mem_filter.2 ⟨mem_range.2 (by omega), ⟨i, by omega⟩⟩, by omega⟩
      · intro s hs; rcases (mem_filter.1 hs).2 with ⟨t, rfl⟩
        rw [show (t + t) / 2 = t by omega, show t + t = 2 * t by omega, show 2 * k - 2 * t = 2 * (k - t) by omega,
          hM_eq_Cu t, hM_eq_Cu (k - t), hM_eq_Cu (a - k)]
        have hf1 : ((2 * t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (k - t)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf3 : ((2 * (a - k)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
        congr 1; field_simp [hf1, hf2, hf3]
    rw [sum_congr rfl hinner, sum_sigma', sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; have := mem_range.1 (mem_sigma.1 hp).1; have := mem_range.1 (mem_sigma.1 hp).2
      exact mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩
    · intro p₁ hp₁ p₂ hp₂ heq; have := mem_range.1 (mem_sigma.1 hp₁).2; have := mem_range.1 (mem_sigma.1 hp₂).2
      have hf1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hf2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa using congrArg Sigma.snd heq
      exact Sigma.ext (by omega) (heq_of_eq hf1)
    · intro q hq; have := mem_range.1 (mem_sigma.1 hq).1; have := mem_range.1 (mem_sigma.1 hq).2
      exact ⟨⟨q.1 + q.2, q.1⟩, mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩, by ext <;> simp⟩
    · intro p hp; have := mem_range.1 (mem_sigma.1 hp).1; have := mem_range.1 (mem_sigma.1 hp).2
      simp only [show a - p.2 - (p.1 - p.2) = a - p.1 by omega]
  have hN_rec : ∀ a, 1 ≤ a → P ^ 2 * ((((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a +
      ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) +
      ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1)) =
      ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
        (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
          (M i * M j * M (a - i - j)) := by
    intro a ha
    have hR_even : ∀ b : ℕ, cU (2 * b) R = (((2 * b).factorial : ℚ)⁻¹) • N b := fun b => by
      ext n; dsimp only [cU, R, N, e]; rw [coeff_mk, coeff_mk, map_smul, coeff_mk, map_sum, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun p _ => ?_; rw [coeff_mk]; ring
    have hD_smul : ∀ (c : ℚ) (f : PowerSeries ℚ), D (c • f) = c • D f := fun c f => by
      ext n; dsimp only [D]; simp; ring
    have hC_sm : ∀ (c : ℚ) (f : PowerSeries ℚ), C c * f = c • f := fun c f => by ext n; simp [coeff_C_mul]
    have hch_c : ∀ m : ℕ, coeff m (coshU - 1) = if m = 0 then 0 else if Even m then (m.factorial : ℚ)⁻¹ else 0 := fun m => by
      dsimp only [coshU, e]; rw [map_sub, map_smul, map_add, coeff_mk, coeff_mk, coeff_one, smul_eq_mul]
      cases m with
      | zero => simp; norm_num
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
        rcases Nat.even_or_odd (k + 1) with he | ho
        · rw [if_pos he, Even.neg_pow he]; ring
        · rw [if_neg (Nat.not_even_iff_odd.2 ho), Odd.neg_pow ho]; ring
    have hsh_c : ∀ m : ℕ, coeff m sinhU = if Odd m then (m.factorial : ℚ)⁻¹ else 0 := fun m => by
      dsimp only [sinhU, e]; rw [map_smul, map_sub, coeff_mk, coeff_mk, smul_eq_mul]
      rcases Nat.even_or_odd m with he | ho
      · rw [if_neg (Nat.not_odd_iff_even.2 he), Even.neg_pow he]; ring
      · rw [if_pos ho, Odd.neg_pow ho]; ring
    have hp := congrArg (fun F => ((2 * a).factorial : ℚ) • cU (2 * a) F) hpde
    rw [hC3_eq a] at hp
    have ht1 : ((2 * a).factorial : ℚ) • cU (2 * a) ((6 : ℚ) • (C (coshU - 1) * Dq R)) =
        ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) := by
      rw [hcU_smul, hcU_mul, smul_smul, smul_sum]
      have hsub : ∑ i ∈ range (2 * a + 1), (((2 * a).factorial : ℚ) * 6) • (cU i (C (coshU - 1)) * cU (2 * a - i) (Dq R)) =
          ∑ i ∈ (range (2 * a + 1)).filter (fun i => i ≠ 0 ∧ Even i),
            (((2 * a).factorial : ℚ) * 6) • (cU i (C (coshU - 1)) * cU (2 * a - i) (Dq R)) := by
        symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        rw [hcU_C, hch_c]; by_cases h0 : i = 0
        · simp [h0]
        · rw [if_neg h0, if_neg (fun he => hnot (mem_filter.2 ⟨hi, h0, he⟩)), map_zero, zero_mul, smul_zero]
      rw [hsub]; refine sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi; have hi' := mem_filter.1 hi; have := mem_range.1 hi'.1; rcases hi'.2.2 with ⟨t, rfl⟩
        exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h; rcases (mem_filter.1 hi₁).2.2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hi₂).2.2 with ⟨t₂, rfl⟩; omega
      · intro k hk; have := mem_Icc.1 hk; exact ⟨2 * k, mem_filter.2 ⟨mem_range.2 (by omega), by omega, ⟨k, by omega⟩⟩, by omega⟩
      · intro i hi; have hi' := mem_filter.1 hi; rcases hi'.2.2 with ⟨t, rfl⟩
        have hlt : t + t ≤ 2 * a := Nat.le_of_lt_succ (mem_range.1 hi'.1)
        rw [show (t + t) / 2 = t by omega, show t + t = 2 * t by omega, show 2 * a - 2 * t = 2 * (a - t) by omega,
          hcU_C, hch_c, if_neg (by omega), if_pos ⟨t, by omega⟩, hcU_Dq, hR_even, hD_smul, hC_sm, smul_smul, smul_smul]
        have hch : (((2 * a).choose (2 * t) : ℚ)) * ((2 * t).factorial : ℚ) * ((2 * (a - t)).factorial : ℚ) = ((2 * a).factorial : ℚ) := by
          rw [show 2 * (a - t) = 2 * a - 2 * t by omega]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * t ≤ 2 * a)
        have hf1 : ((2 * t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (a - t)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        congr 1; field_simp [hf1, hf2]; linarith
    have ht2 : ((2 * a).factorial : ℚ) • cU (2 * a) (C (coshU - 1) * Du (Du R)) =
        ∑ k ∈ Icc 1 a, (((2 * a).choose (2 * k) : ℚ)) • N (a - k + 1) := by
      rw [hcU_mul, smul_sum]
      have hsub : ∑ i ∈ range (2 * a + 1), ((2 * a).factorial : ℚ) • (cU i (C (coshU - 1)) * cU (2 * a - i) (Du (Du R))) =
          ∑ i ∈ (range (2 * a + 1)).filter (fun i => i ≠ 0 ∧ Even i),
            ((2 * a).factorial : ℚ) • (cU i (C (coshU - 1)) * cU (2 * a - i) (Du (Du R))) := by
        symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        rw [hcU_C, hch_c]; by_cases h0 : i = 0
        · simp [h0]
        · rw [if_neg h0, if_neg (fun he => hnot (mem_filter.2 ⟨hi, h0, he⟩)), map_zero, zero_mul, smul_zero]
      rw [hsub]; refine sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi; have hi' := mem_filter.1 hi; have := mem_range.1 hi'.1; rcases hi'.2.2 with ⟨t, rfl⟩
        exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h; rcases (mem_filter.1 hi₁).2.2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hi₂).2.2 with ⟨t₂, rfl⟩; omega
      · intro k hk; have := mem_Icc.1 hk; exact ⟨2 * k, mem_filter.2 ⟨mem_range.2 (by omega), by omega, ⟨k, by omega⟩⟩, by omega⟩
      · intro i hi; have hi' := mem_filter.1 hi; rcases hi'.2.2 with ⟨t, rfl⟩
        have hlt : t + t ≤ 2 * a := Nat.le_of_lt_succ (mem_range.1 hi'.1)
        rw [show (t + t) / 2 = t by omega, show t + t = 2 * t by omega, show 2 * a - 2 * t = 2 * (a - t) by omega,
          hcU_C, hch_c, if_neg (by omega), if_pos ⟨t, by omega⟩, hcU_Du, hcU_Du,
          show 2 * (a - t) + 1 + 1 = 2 * (a - t + 1) by omega, hR_even, hC_sm, smul_smul, smul_smul, smul_smul, smul_smul]
        have hch : (((2 * a).choose (2 * t) : ℚ)) * ((2 * t).factorial : ℚ) * ((2 * (a - t)).factorial : ℚ) = ((2 * a).factorial : ℚ) := by
          rw [show 2 * (a - t) = 2 * a - 2 * t by omega]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * t ≤ 2 * a)
        have hfac2 : ((2 * (a - t + 1)).factorial : ℚ) =
            ((2 * ((a - t : ℕ) : ℚ) + 2) * (2 * ((a - t : ℕ) : ℚ) + 1)) * ((2 * (a - t)).factorial : ℚ) := by
          rw [show 2 * (a - t + 1) = (2 * (a - t) + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
        have hf1 : ((2 * t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (a - t)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf3 : ((2 * (a - t + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        congr 1; field_simp [hf1, hf2, hf3]; rw [hfac2]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        linear_combination -(2 * ((a - t : ℕ) : ℚ) + 2) * (2 * ((a - t : ℕ) : ℚ) + 1) * hch
    have ht3 : ((2 * a).factorial : ℚ) • cU (2 * a) (C sinhU * Du R) =
        ∑ k ∈ Icc 1 a, (((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) := by
      rw [hcU_mul, smul_sum]
      have hsub : ∑ i ∈ range (2 * a + 1), ((2 * a).factorial : ℚ) • (cU i (C sinhU) * cU (2 * a - i) (Du R)) =
          ∑ i ∈ (range (2 * a + 1)).filter Odd, ((2 * a).factorial : ℚ) • (cU i (C sinhU) * cU (2 * a - i) (Du R)) := by
        symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        rw [hcU_C, hsh_c, if_neg (fun ho => hnot (mem_filter.2 ⟨hi, ho⟩)), map_zero, zero_mul, smul_zero]
      rw [hsub]; refine sum_bij (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_
      · intro i hi; rcases (mem_filter.1 hi).2 with ⟨t, rfl⟩; have := mem_range.1 (mem_filter.1 hi).1
        exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h; rcases (mem_filter.1 hi₁).2 with ⟨t₁, rfl⟩; rcases (mem_filter.1 hi₂).2 with ⟨t₂, rfl⟩; omega
      · intro k hk; have := mem_Icc.1 hk; exact ⟨2 * k - 1, mem_filter.2 ⟨mem_range.2 (by omega), ⟨k - 1, by omega⟩⟩, by omega⟩
      · intro i hi; rcases (mem_filter.1 hi).2 with ⟨t, rfl⟩
        have hlt : 2 * t + 1 ≤ 2 * a := Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 hi).1)
        rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
          show 2 * a - (2 * t + 1) = 2 * (a - (t + 1)) + 1 by omega, hcU_C, hsh_c, if_pos ⟨t, rfl⟩, hcU_Du,
          show 2 * (a - (t + 1)) + 1 + 1 = 2 * (a - (t + 1) + 1) by omega, hR_even, hC_sm, smul_smul, smul_smul, smul_smul]
        have hch : (((2 * a).choose (2 * t + 1) : ℚ)) * ((2 * t + 1).factorial : ℚ) * ((2 * (a - (t + 1)) + 1).factorial : ℚ) = ((2 * a).factorial : ℚ) := by
          rw [show 2 * (a - (t + 1)) + 1 = 2 * a - (2 * t + 1) by omega]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * t + 1 ≤ 2 * a)
        have hfac1 : ((2 * (a - (t + 1) + 1)).factorial : ℚ) =
            (2 * ((a - (t + 1) : ℕ) : ℚ) + 2) * ((2 * (a - (t + 1)) + 1).factorial : ℚ) := by
          rw [show 2 * (a - (t + 1) + 1) = (2 * (a - (t + 1)) + 1) + 1 by omega, Nat.factorial_succ]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
        have hf1 : ((2 * t + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (a - (t + 1)) + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf3 : ((2 * (a - (t + 1) + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        congr 1; field_simp [hf1, hf2, hf3]; rw [hfac1]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        linear_combination -(2 * ((a - (t + 1) : ℕ) : ℚ) + 2) * hch
    have ht4 : ((2 * a).factorial : ℚ) • cU (2 * a) R = N a := by
      rw [hR_even, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
    rw [hcU_add, hcU_sub, hcU_add, smul_add, smul_sub, smul_add, ht1, ht2, ht3, ht4] at hp
    have h1mem : (1 : ℕ) ∈ Icc 1 a := mem_Icc.2 ⟨le_refl 1, ha⟩
    have herase : (Icc 1 a).erase 1 = Icc 2 a := by ext x; simp only [mem_erase, mem_Icc]; omega
    have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
    have h2sp : ∑ k ∈ Icc 1 a, (((2 * a).choose (2 * k) : ℚ)) • N (a - k + 1) =
        (((2 * a).choose 2 : ℚ)) • N a + ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ)) • N (a - k + 1) := by
      rw [← add_sum_erase _ _ h1mem, herase, ha1]
    have h3sp : ∑ k ∈ Icc 1 a, (((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) =
        (((2 * a).choose 1 : ℚ)) • N a + ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) := by
      rw [← add_sum_erase _ _ h1mem, herase, ha1]
    rw [h2sp, h3sp] at hp
    have hc2 : ((2 * a).choose 2 : ℚ) = (a : ℚ) * (2 * (a : ℚ) - 1) := by
      have h2' : 2 * ((2 * a).choose 2) = 2 * a * (2 * a - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_mul_right 2 a) _)
      have h2q : (2 : ℚ) * ((2 * a).choose 2 : ℚ) = 2 * (a : ℚ) * (2 * (a : ℚ) - 1) := by
        have : (2 * ((2 * a).choose 2) : ℚ) = (2 * a * (2 * a - 1) : ℕ) := by exact_mod_cast h2'
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * a)] at this; push_cast at this; linarith
      linarith
    have hcoeff : (((2 * a).choose 2 : ℚ) - ((2 * a).choose 1 : ℚ) + 1) = (((a - 1) * (2 * a - 1) : ℕ) : ℚ) := by
      rw [hc2, Nat.choose_one_right, Nat.cast_mul (a - 1), Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ 2 * a)]; push_cast; ring
    have hcomb : (((2 * a).choose 2 : ℚ)) • N a - (((2 * a).choose 1 : ℚ)) • N a + N a = (((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a := by
      rw [← hcoeff, add_smul, sub_smul, one_smul]
    have hsum_sub : ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ)) • N (a - k + 1) -
        ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) =
        ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun k _ => (sub_smul _ _ _).symm
    have heq_rec : (((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a +
        ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) +
        ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1) =
        eu ^ 2 * ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
          (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
            (M i * M j * M (a - i - j)) := by
      rw [← hp, ← hcomb, ← hsum_sub]; ring
    have hm := congrArg (P ^ 2 * ·) heq_rec
    rw [← mul_assoc, ← mul_pow, hPeu, one_pow, one_mul] at hm
    exact hm
  exact ⟨hDP, hE2, hE4, hE6, hE8, hE10, hE12, hE14, hDel, hM_rec, hN_rec⟩

end OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1
