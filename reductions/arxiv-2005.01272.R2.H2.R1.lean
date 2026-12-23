import OMAReductions.R_arxiv_2005_01272_R2

namespace OMA.R_arxiv_2005_01272_R2_H2_R1

open OMA.S_arxiv_2005_01272 PowerSeries Finset

private lemma psZ_cancel_200 {f g : PowerSeries ℤ} (h : (200 : PowerSeries ℤ) * f = (200 : PowerSeries ℤ) * g) : f = g := by
  ext n
  have hc := congrArg (coeff n) h
  rw [show (200 : PowerSeries ℤ) = C (200 : ℤ) by rw [map_ofNat], coeff_C_mul, coeff_C_mul] at hc
  omega

set_option maxHeartbeats 800000 in
private lemma mod5_rank_core
    (eu E5Z P1Z P2Z L1Z L2Z AZ BZ CZ R1Z R2Z ER1Z ER2Z G13 : PowerSeries ℤ)
    (hER1 : eu * R1Z = ER1Z) (hER2 : eu * R2Z = ER2Z)
    (hE5u : IsUnit E5Z) (hP1u : IsUnit P1Z) (hP2u : IsUnit P2Z)
    (hP2c : constantCoeff P2Z = 1)
    (hPA : P1Z ^ 2 * AZ = E5Z * P2Z) (hPB : P1Z * BZ = E5Z) (hPC : P2Z * CZ = E5Z)
    (hEPP : E5Z * P1Z * P2Z = eu)
    (hE0 : P1Z * (mk fun n => coeff (5 * n + 0) eu) = E5Z * P2Z)
    (hE1 : (mk fun n => coeff (5 * n + 1) eu) = -E5Z)
    (hE2 : P2Z * (mk fun n => coeff (5 * n + 2) eu) = -(E5Z * P1Z))
    (hE3 : (mk fun n => coeff (5 * n + 3) eu) = 0)
    (hE4 : (mk fun n => coeff (5 * n + 4) eu) = 0)
    (hm1 : P2Z ^ 3 * (L1Z - 3 * L2Z) = X * E5Z ^ 2 * P1Z ^ 2)
    (hm2 : P1Z ^ 3 * (3 * L1Z + L2Z + 1) = E5Z ^ 2 * P2Z ^ 2)
    (hEq1A : P1Z * (P2Z * (2 * (mk fun n => coeff (5 * n + 2) ER1Z)) - P1Z * (2 * (mk fun n => coeff (5 * n + 1) ER1Z))) = -(2 * E5Z ^ 2 * P2Z * (1 + 5 * L2Z)))
    (hEq1B : P2Z * (P1Z * (2 * (mk fun n => coeff (5 * n + 3) ER1Z)) + P2Z * (2 * (mk fun n => coeff (5 * n + 4) ER1Z))) = 2 * E5Z ^ 2 * P1Z * (1 + 5 * L1Z))
    (hEq1C : P1Z * P2Z * (2 * (PowerSeries.mk fun n => coeff (5 * n + 0) ER1Z)) + P2Z ^ 2 * (2 * (PowerSeries.mk fun n => coeff (5 * n + 1) ER1Z)) - X * P1Z ^ 2 * (2 * (PowerSeries.mk fun n => coeff (5 * n + 4) ER1Z)) = -(2 * P1Z * P2Z * L2Z * (3 + 10 * L1Z)))
    (hEq2A : 2 * (mk fun n => coeff (5 * n + 2) ER2Z) = 0)
    (hEq2B : P2Z * (P1Z * (2 * (mk fun n => coeff (5 * n + 3) ER2Z)) + P2Z * (2 * (mk fun n => coeff (5 * n + 4) ER2Z))) - 10 * P2Z ^ 2 * G13 = -(2 * E5Z ^ 2 * P1Z * (2 + 5 * L1Z)))
    (hEq2C : P1Z * P2Z * (2 * (PowerSeries.mk fun n => coeff (5 * n + 0) ER2Z)) - X * P1Z ^ 2 * (2 * (PowerSeries.mk fun n => coeff (5 * n + 4) ER2Z)) + 20 * X * P1Z ^ 2 * G13 = 5 * X * E5Z ^ 4 - P1Z * P2Z * (L1Z - L2Z) * (1 + 5 * (L1Z - L2Z)))
    (hEq2D1 : P2Z ^ 2 * (2 * (mk fun n => coeff (5 * n + 1) ER2Z)) = 10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13) :
    let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
    d5 1 R1Z = BZ * (-2 * L1Z + 3 * L2Z) ∧
    d5 2 R1Z = CZ * (-1 - 3 * L1Z - 2 * L2Z) ∧
    eu * d5 4 R1Z = -(E5Z ^ 4) ∧
    d5 0 R2Z = AZ * (-2 * L1Z + 5 * L2Z) ∧
    d5 2 R2Z = -(CZ * (L1Z - L2Z)) ∧
    eu * d5 4 R2Z = -(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13 := by
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  let ps5 : PowerSeries ℤ → PowerSeries ℤ := fun f => mk fun n => if 5 ∣ n then coeff (n / 5) f else 0
  change P1Z * d5 0 eu = E5Z * P2Z at hE0
  change d5 1 eu = -E5Z at hE1
  change P2Z * d5 2 eu = -(E5Z * P1Z) at hE2
  change d5 3 eu = 0 at hE3
  change d5 4 eu = 0 at hE4
  change P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z)) = -(2 * E5Z ^ 2 * P2Z * (1 + 5 * L2Z)) at hEq1A
  change P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z)) = 2 * E5Z ^ 2 * P1Z * (1 + 5 * L1Z) at hEq1B
  change P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) - X * P1Z ^ 2 * (2 * d5 4 ER1Z) = -(2 * P1Z * P2Z * L2Z * (3 + 10 * L1Z)) at hEq1C
  change 2 * d5 2 ER2Z = 0 at hEq2A
  change P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z)) - 10 * P2Z ^ 2 * G13 = -(2 * E5Z ^ 2 * P1Z * (2 + 5 * L1Z)) at hEq2B
  change P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z) + 20 * X * P1Z ^ 2 * G13 = 5 * X * E5Z ^ 4 - P1Z * P2Z * (L1Z - L2Z) * (1 + 5 * (L1Z - L2Z)) at hEq2C
  change P2Z ^ 2 * (2 * d5 1 ER2Z) = 10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13 at hEq2D1
  have hcmul : ∀ (f g : PowerSeries ℤ) (n : ℕ), coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := fun f g n => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  have hps5_neg : ∀ f, ps5 (-f) = -ps5 f := fun f => by ext n; dsimp only [ps5]; simp; split_ifs <;> simp
  have hps5_mul : ∀ f g, ps5 (f * g) = ps5 f * ps5 g := fun f g => by
    ext n
    rw [hcmul (ps5 f) (ps5 g) n]; dsimp only [ps5]; rw [coeff_mk]; split_ifs with h5
    · rcases h5 with ⟨q, rfl⟩
      rw [Nat.mul_div_right _ (by omega), hcmul f g q]
      have hsub : ∑ i ∈ range (5 * q + 1), coeff i (mk fun m => if 5 ∣ m then coeff (m / 5) f else 0) *
            coeff (5 * q - i) (mk fun m => if 5 ∣ m then coeff (m / 5) g else 0) =
          ∑ i ∈ (range (5 * q + 1)).filter (5 ∣ ·), coeff i (mk fun m => if 5 ∣ m then coeff (m / 5) f else 0) *
            coeff (5 * q - i) (mk fun m => if 5 ∣ m then coeff (m / 5) g else 0) := by
        symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        rw [coeff_mk, if_neg (fun hd => hnot (mem_filter.2 ⟨hi, hd⟩)), zero_mul]
      rw [hsub]; symm; refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_range.1 (mem_filter.1 hi).1; exact mem_range.2 (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq; rcases (mem_filter.1 hi₁).2 with ⟨a, rfl⟩; rcases (mem_filter.1 hi₂).2 with ⟨b, rfl⟩; omega
      · intro k hk; have := mem_range.1 hk; exact ⟨5 * k, mem_filter.2 ⟨mem_range.2 (by omega), ⟨k, rfl⟩⟩, by omega⟩
      · intro i hi; rcases (mem_filter.1 hi).2 with ⟨a, rfl⟩
        have ha : a ≤ q := by have := mem_range.1 (mem_filter.1 hi).1; omega
        rw [coeff_mk, coeff_mk, if_pos ⟨a, rfl⟩, if_pos ⟨q - a, by omega⟩, Nat.mul_div_right _ (by omega),
          show (5 * q - 5 * a) / 5 = q - a by omega]
    · symm; refine sum_eq_zero fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.1 hi)
      rw [coeff_mk, coeff_mk]; split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, hb⟩; exact h5 ⟨a + b, by omega⟩
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  have hd5_add : ∀ r f g, d5 r (f + g) = d5 r f + d5 r g := fun r f g => by ext n; dsimp only [d5]; simp
  have hd5_sub : ∀ r f g, d5 r (f - g) = d5 r f - d5 r g := fun r f g => by ext n; dsimp only [d5]; simp
  have hd5_Xp : ∀ r s (hr : r < 5) (hs : s < 5) (f : PowerSeries ℤ), d5 r (X ^ s * ps5 f) = if r = s then f else 0 := fun r s hr hs f => by
    ext n; dsimp only [d5, ps5]; rw [coeff_mk, coeff_X_pow_mul']
    by_cases hrs : r = s
    · subst hrs; rw [if_pos (by omega), if_pos rfl, coeff_mk, if_pos ⟨n, by omega⟩, show (5 * n + r - r) / 5 = n by omega]
    · rw [if_neg hrs, map_zero]; split_ifs with h1
      · rw [coeff_mk, if_neg (by rintro ⟨q, hq⟩; omega)]
      · rfl
  have hXmul : ∀ (n : ℕ) (f : PowerSeries ℤ), coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := fun n f => by
    rw [← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul']
  have hd5_decomp : ∀ f, f = ps5 (d5 0 f) + X * ps5 (d5 1 f) + X ^ 2 * ps5 (d5 2 f) + X ^ 3 * ps5 (d5 3 f) + X ^ 4 * ps5 (d5 4 f) := fun f => by
    ext n; dsimp only [ps5, d5]
    simp only [map_add, hXmul, coeff_X_pow_mul', coeff_mk]
    have hq : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hm with h0 | h1 | h2 | h3 | h4
    · have hd0 : 5 ∣ n := ⟨n / 5, by omega⟩
      have hd1 : ∀ (_ : 1 ≤ n), ¬(5 ∣ n - 1) := by intro _ ⟨q, hq⟩; omega
      have hd2 : ∀ (_ : 2 ≤ n), ¬(5 ∣ n - 2) := by intro _ ⟨q, hq⟩; omega
      have hd3 : ∀ (_ : 3 ≤ n), ¬(5 ∣ n - 3) := by intro _ ⟨q, hq⟩; omega
      have hd4 : ∀ (_ : 4 ≤ n), ¬(5 ∣ n - 4) := by intro _ ⟨q, hq⟩; omega
      rw [if_pos hd0, show 5 * (n / 5) + 0 = n by omega]
      have t1 : (if 1 ≤ n then if 5 ∣ n - 1 then coeff (5 * ((n - 1) / 5) + 1) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd1 a); rfl; rfl
      have t2 : (if 2 ≤ n then if 5 ∣ n - 2 then coeff (5 * ((n - 2) / 5) + 2) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd2 a); rfl; rfl
      have t3 : (if 3 ≤ n then if 5 ∣ n - 3 then coeff (5 * ((n - 3) / 5) + 3) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd3 a); rfl; rfl
      have t4 : (if 4 ≤ n then if 5 ∣ n - 4 then coeff (5 * ((n - 4) / 5) + 4) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd4 a); rfl; rfl
      rw [t1, t2, t3, t4]; ring
    · have hd0 : ¬(5 ∣ n) := by rintro ⟨q, hq⟩; omega
      have hd1 : 5 ∣ n - 1 := ⟨n / 5, by omega⟩
      have hd2 : ∀ (_ : 2 ≤ n), ¬(5 ∣ n - 2) := by intro _ ⟨q, hq⟩; omega
      have hd3 : ∀ (_ : 3 ≤ n), ¬(5 ∣ n - 3) := by intro _ ⟨q, hq⟩; omega
      have hd4 : ∀ (_ : 4 ≤ n), ¬(5 ∣ n - 4) := by intro _ ⟨q, hq⟩; omega
      rw [if_neg hd0, if_pos (by omega : 1 ≤ n), if_pos hd1, show 5 * ((n - 1) / 5) + 1 = n by omega]
      have t2 : (if 2 ≤ n then if 5 ∣ n - 2 then coeff (5 * ((n - 2) / 5) + 2) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd2 a); rfl; rfl
      have t3 : (if 3 ≤ n then if 5 ∣ n - 3 then coeff (5 * ((n - 3) / 5) + 3) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd3 a); rfl; rfl
      have t4 : (if 4 ≤ n then if 5 ∣ n - 4 then coeff (5 * ((n - 4) / 5) + 4) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd4 a); rfl; rfl
      rw [t2, t3, t4]; ring
    · have hd0 : ¬(5 ∣ n) := by rintro ⟨q, hq⟩; omega
      have hd1 : ¬(5 ∣ n - 1) := by rintro ⟨q, hq⟩; omega
      have hd2 : 5 ∣ n - 2 := ⟨n / 5, by omega⟩
      have hd3 : ∀ (_ : 3 ≤ n), ¬(5 ∣ n - 3) := by intro _ ⟨q, hq⟩; omega
      have hd4 : ∀ (_ : 4 ≤ n), ¬(5 ∣ n - 4) := by intro _ ⟨q, hq⟩; omega
      rw [if_neg hd0, if_pos (by omega : 1 ≤ n), if_neg hd1, if_pos (by omega : 2 ≤ n), if_pos hd2, show 5 * ((n - 2) / 5) + 2 = n by omega]
      have t3 : (if 3 ≤ n then if 5 ∣ n - 3 then coeff (5 * ((n - 3) / 5) + 3) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd3 a); rfl; rfl
      have t4 : (if 4 ≤ n then if 5 ∣ n - 4 then coeff (5 * ((n - 4) / 5) + 4) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd4 a); rfl; rfl
      rw [t3, t4]; ring
    · have hd0 : ¬(5 ∣ n) := by rintro ⟨q, hq⟩; omega
      have hd1 : ¬(5 ∣ n - 1) := by rintro ⟨q, hq⟩; omega
      have hd2 : ¬(5 ∣ n - 2) := by rintro ⟨q, hq⟩; omega
      have hd3 : 5 ∣ n - 3 := ⟨n / 5, by omega⟩
      have hd4 : ∀ (_ : 4 ≤ n), ¬(5 ∣ n - 4) := by intro _ ⟨q, hq⟩; omega
      rw [if_neg hd0, if_pos (by omega : 1 ≤ n), if_neg hd1, if_pos (by omega : 2 ≤ n), if_neg hd2, if_pos (by omega : 3 ≤ n), if_pos hd3, show 5 * ((n - 3) / 5) + 3 = n by omega]
      have t4 : (if 4 ≤ n then if 5 ∣ n - 4 then coeff (5 * ((n - 4) / 5) + 4) f else 0 else 0) = 0 := by split_ifs with a b; exact absurd b (hd4 a); rfl; rfl
      rw [t4]; ring
    · have hd0 : ¬(5 ∣ n) := by rintro ⟨q, hq⟩; omega
      have hd1 : ¬(5 ∣ n - 1) := by rintro ⟨q, hq⟩; omega
      have hd2 : ¬(5 ∣ n - 2) := by rintro ⟨q, hq⟩; omega
      have hd3 : ¬(5 ∣ n - 3) := by rintro ⟨q, hq⟩; omega
      have hd4 : 5 ∣ n - 4 := ⟨n / 5, by omega⟩
      rw [if_neg hd0, if_pos (by omega : 1 ≤ n), if_neg hd1, if_pos (by omega : 2 ≤ n), if_neg hd2, if_pos (by omega : 3 ≤ n), if_neg hd3, if_pos (by omega : 4 ≤ n), if_pos hd4, show 5 * ((n - 4) / 5) + 4 = n by omega]
      ring
  have hd5_ps5_mul : ∀ r (hr : r < 5) (a b : PowerSeries ℤ), d5 r (ps5 a * b) = a * d5 r b := fun r hr a b => by
    ext n; dsimp only [d5, ps5]; rw [coeff_mk, hcmul, hcmul]
    have hsub : ∑ i ∈ range (5 * n + r + 1), coeff i (mk fun m => if 5 ∣ m then coeff (m / 5) a else 0) * coeff (5 * n + r - i) b =
        ∑ i ∈ (range (5 * n + r + 1)).filter (5 ∣ ·), coeff i (mk fun m => if 5 ∣ m then coeff (m / 5) a else 0) * coeff (5 * n + r - i) b := by
      symm; refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
      rw [coeff_mk, if_neg (fun hd => hnot (mem_filter.2 ⟨hi, hd⟩)), zero_mul]
    rw [hsub]; refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
    · intro i hi; have := mem_range.1 (mem_filter.1 hi).1; exact mem_range.2 (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq; rcases (mem_filter.1 hi₁).2 with ⟨x, rfl⟩; rcases (mem_filter.1 hi₂).2 with ⟨y, rfl⟩; omega
    · intro k hk; have := mem_range.1 hk; exact ⟨5 * k, mem_filter.2 ⟨mem_range.2 (by omega), ⟨k, rfl⟩⟩, by omega⟩
    · intro i hi; rcases (mem_filter.1 hi).2 with ⟨x, rfl⟩
      have hx : x ≤ n := by have := mem_range.1 (mem_filter.1 hi).1; omega
      rw [coeff_mk, if_pos ⟨x, rfl⟩, Nat.mul_div_right _ (by omega), coeff_mk, show 5 * n + r - 5 * x = 5 * (n - x) + r by omega]
  have hd5_mul : ∀ (f g : PowerSeries ℤ) (r : ℕ) (hr : r < 5),
      d5 r (f * g) = (∑ s ∈ range (r + 1), d5 s f * d5 (r - s) g) + X * ∑ s ∈ Icc (r + 1) 4, d5 s f * d5 (r + 5 - s) g := fun f g r hr => by
    ext n; dsimp only [d5]
    rw [coeff_mk, hcmul, map_add, map_sum, hXmul]
    have hpart : ∑ i ∈ range (5 * n + r + 1), coeff i f * coeff (5 * n + r - i) g =
        ∑ s ∈ range 5, ∑ i ∈ (range (5 * n + r + 1)).filter (fun i => i % 5 = s), coeff i f * coeff (5 * n + r - i) g := by
      symm; exact sum_fiberwise_of_maps_to (fun i _ => mem_range.2 (Nat.mod_lt i (by omega))) _
    rw [hpart]
    have hsplit : range 5 = range (r + 1) ∪ Icc (r + 1) 4 := by ext x; simp only [mem_union, mem_range, mem_Icc]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Icc] at h1 h2; omega)]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hs' : s ≤ r := Nat.le_of_lt_succ (mem_range.1 hs)
      rw [hcmul]
      refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_range.1 (mem_filter.1 hi).1; exact mem_range.2 (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq; have h1 := (mem_filter.1 hi₁).2; have h2 := (mem_filter.1 hi₂).2; omega
      · intro k hk; have := mem_range.1 hk
        exact ⟨5 * k + s, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
      · intro i hi; have h1 := (mem_filter.1 hi).2; have h2 := mem_range.1 (mem_filter.1 hi).1
        rw [coeff_mk, coeff_mk, show 5 * (i / 5) + s = i by omega, show 5 * (n - i / 5) + (r - s) = 5 * n + r - i by omega]
    · cases n with
      | zero =>
        rw [if_neg (by omega)]
        refine sum_eq_zero fun s hs => ?_
        have hs' := mem_Icc.1 hs
        refine sum_eq_zero fun i hi => ?_
        have h1 := mem_range.1 (mem_filter.1 hi).1; have h2 := (mem_filter.1 hi).2; omega
      | succ m =>
        rw [if_pos (by omega : 1 ≤ m + 1), Nat.succ_sub_one, map_sum]
        refine sum_congr rfl fun s hs => ?_
        have hs' := mem_Icc.1 hs
        rw [hcmul]
        refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
        · intro i hi; have h1 := mem_range.1 (mem_filter.1 hi).1; have h2 := (mem_filter.1 hi).2; exact mem_range.2 (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq; have h1 := (mem_filter.1 hi₁).2; have h2 := (mem_filter.1 hi₂).2; omega
        · intro k hk; have := mem_range.1 hk
          exact ⟨5 * k + s, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
        · intro i hi; have h1 := (mem_filter.1 hi).2; have h2 := mem_range.1 (mem_filter.1 hi).1
          rw [coeff_mk, coeff_mk, show 5 * (i / 5) + s = i by omega, show 5 * (m - i / 5) + (r + 5 - s) = 5 * (m + 1) + r - i by omega]
  let a0Z : PowerSeries ℤ := P2Z ^ 8 - 3 * X * P1Z ^ 5 * P2Z ^ 3
  let a1Z : PowerSeries ℤ := P1Z * P2Z ^ 7 + 2 * X * P1Z ^ 6 * P2Z ^ 2
  let a2Z : PowerSeries ℤ := 2 * P1Z ^ 2 * P2Z ^ 6 - X * P1Z ^ 7 * P2Z
  let a3Z : PowerSeries ℤ := 3 * P1Z ^ 3 * P2Z ^ 5 + X * P1Z ^ 8
  let a4Z : PowerSeries ℤ := 5 * P1Z ^ 4 * P2Z ^ 4
  let DeltaZ : PowerSeries ℤ := P2Z ^ 10 - 11 * X * P1Z ^ 5 * P2Z ^ 5 - X ^ 2 * P1Z ^ 10
  let AdjZ : PowerSeries ℤ := ps5 a0Z + X * ps5 a1Z + X ^ 2 * ps5 a2Z + X ^ 3 * ps5 a3Z + X ^ 4 * ps5 a4Z
  have hDeltau : IsUnit DeltaZ := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    dsimp only [DeltaZ]
    simp only [map_sub, map_mul, map_pow, map_ofNat, hP2c, constantCoeff_X,
      one_pow, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    exact isUnit_one
  have hAdis : d5 0 AdjZ = a0Z ∧ d5 1 AdjZ = a1Z ∧ d5 2 AdjZ = a2Z ∧ d5 3 AdjZ = a3Z ∧ d5 4 AdjZ = a4Z := by
    have hdis : ∀ r < 5, d5 r AdjZ =
        if r = 0 then a0Z else if r = 1 then a1Z else if r = 2 then a2Z else if r = 3 then a3Z else a4Z := fun r hr => by
      dsimp only [AdjZ]
      have h0 : ps5 a0Z = X ^ 0 * ps5 a0Z := by simp
      have h1 : X * ps5 a1Z = X ^ 1 * ps5 a1Z := by simp
      rw [hd5_add, hd5_add, hd5_add, hd5_add, h0, h1,
        hd5_Xp r 0 hr (by omega), hd5_Xp r 1 hr (by omega), hd5_Xp r 2 hr (by omega),
        hd5_Xp r 3 hr (by omega), hd5_Xp r 4 hr (by omega)]
      have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
    exact ⟨by simpa using hdis 0 (by omega), by simpa using hdis 1 (by omega),
      by simpa using hdis 2 (by omega), by simpa using hdis 3 (by omega), by simpa using hdis 4 (by omega)⟩
  have hAdj_eu : ps5 (P1Z * P2Z) * AdjZ * eu = ps5 (E5Z * DeltaZ) := by
    have hPE : ps5 (P1Z * P2Z) * eu = ps5 (E5Z * P2Z ^ 2) - X * ps5 (E5Z * P1Z * P2Z) - X ^ 2 * ps5 (E5Z * P1Z ^ 2) := by
      conv_lhs => rw [hd5_decomp eu]
      rw [hE1, hE3, hE4]
      have h0 : ps5 (P1Z * P2Z) * ps5 (d5 0 eu) = ps5 (E5Z * P2Z ^ 2) := by
        rw [← hps5_mul]; congr 1
        calc P1Z * P2Z * d5 0 eu = P2Z * (P1Z * d5 0 eu) := by ring
          _ = P2Z * (E5Z * P2Z) := by rw [hE0]
          _ = E5Z * P2Z ^ 2 := by ring
      have h1 : ps5 (P1Z * P2Z) * ps5 (-E5Z) = -ps5 (E5Z * P1Z * P2Z) := by
        rw [← hps5_mul, ← hps5_neg]; congr 1; ring
      have h2 : ps5 (P1Z * P2Z) * ps5 (d5 2 eu) = -ps5 (E5Z * P1Z ^ 2) := by
        rw [← hps5_mul, ← hps5_neg]; congr 1
        calc P1Z * P2Z * d5 2 eu = P1Z * (P2Z * d5 2 eu) := by ring
          _ = P1Z * -(E5Z * P1Z) := by rw [hE2]
          _ = -(E5Z * P1Z ^ 2) := by ring
      have h00 : ps5 (0 : PowerSeries ℤ) = 0 := by ext n; dsimp only [ps5]; simp
      rw [h00]
      calc ps5 (P1Z * P2Z) * (ps5 (d5 0 eu) + X * ps5 (-E5Z) + X ^ 2 * ps5 (d5 2 eu) + X ^ 3 * 0 + X ^ 4 * 0)
          = ps5 (P1Z * P2Z) * ps5 (d5 0 eu) + X * (ps5 (P1Z * P2Z) * ps5 (-E5Z)) + X ^ 2 * (ps5 (P1Z * P2Z) * ps5 (d5 2 eu)) := by ring
        _ = ps5 (E5Z * P2Z ^ 2) - X * ps5 (E5Z * P1Z * P2Z) - X ^ 2 * ps5 (E5Z * P1Z ^ 2) := by rw [h0, h1, h2]; ring
    rw [show ps5 (P1Z * P2Z) * AdjZ * eu = AdjZ * (ps5 (P1Z * P2Z) * eu) by ring, hPE]
    let F := ps5 (E5Z * P2Z ^ 2) - X * ps5 (E5Z * P1Z * P2Z) - X ^ 2 * ps5 (E5Z * P1Z ^ 2)
    have hFdis : d5 0 F = E5Z * P2Z ^ 2 ∧ d5 1 F = -(E5Z * P1Z * P2Z) ∧ d5 2 F = -(E5Z * P1Z ^ 2) ∧ d5 3 F = 0 ∧ d5 4 F = 0 := by
      have hdis : ∀ r < 5, d5 r F =
          if r = 0 then E5Z * P2Z ^ 2 else if r = 1 then -(E5Z * P1Z * P2Z) else if r = 2 then -(E5Z * P1Z ^ 2) else 0 := fun r hr => by
        dsimp only [F]
        have h0 : ps5 (E5Z * P2Z ^ 2) = X ^ 0 * ps5 (E5Z * P2Z ^ 2) := by simp
        have h1 : X * ps5 (E5Z * P1Z * P2Z) = X ^ 1 * ps5 (E5Z * P1Z * P2Z) := by simp
        rw [hd5_sub, hd5_sub, h0, h1, hd5_Xp r 0 hr (by omega), hd5_Xp r 1 hr (by omega), hd5_Xp r 2 hr (by omega)]
        have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
      exact ⟨by simpa using hdis 0 (by omega), by simpa using hdis 1 (by omega),
        by simpa using hdis 2 (by omega), by simpa using hdis 3 (by omega), by simpa using hdis 4 (by omega)⟩
    obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := hAdis
    obtain ⟨hF0, hF1, hF2, hF3, hF4⟩ := hFdis
    have hAF : ∀ r < 5, d5 r (AdjZ * F) = if r = 0 then E5Z * DeltaZ else 0 := fun r hr => by
      rw [hd5_mul AdjZ F r hr]
      have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 1 4 = {1, 2, 3, 4} by decide,
          sum_insert, mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self,
          Nat.reduceSub, hA0, hA1, hA2, hA3, hA4, hF0, hF1, hF2, hF3, hF4, ↓reduceIte]
        dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z, DeltaZ]; ring
      · simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 2 4 = {2, 3, 4} by decide,
          sum_insert, mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self,
          Nat.reduceSub, Nat.reduceAdd, hA0, hA1, hA2, hA3, hA4, hF0, hF1, hF2, hF3, hF4, ↓reduceIte]
        dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
      · simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 3 4 = {3, 4} by decide,
          sum_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true,
          Nat.reduceSub, Nat.reduceAdd, hA0, hA1, hA2, hA3, hA4, hF0, hF1, hF2, hF3, hF4, OfNat.ofNat_ne_zero, ↓reduceIte]
        dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
      · simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 4 4 = {4} by decide,
          sum_singleton, Nat.reduceSub, Nat.reduceAdd, hA0, hA1, hA2, hA3, hA4, hF0, hF1, hF2, hF3, hF4, OfNat.ofNat_ne_zero, ↓reduceIte]
        dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
      · simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 5 4 = ∅ by decide,
          sum_empty, Nat.reduceSub, hA0, hA1, hA2, hA3, hA4, hF0, hF1, hF2, hF3, hF4, OfNat.ofNat_ne_zero, ↓reduceIte]
        dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    change AdjZ * F = ps5 (E5Z * DeltaZ)
    rw [hd5_decomp (AdjZ * F), hAF 0 (by omega), hAF 1 (by omega), hAF 2 (by omega), hAF 3 (by omega), hAF 4 (by omega)]
    have h00 : ps5 (0 : PowerSeries ℤ) = 0 := by ext n; dsimp only [ps5]; simp
    simp [h00]
  have hinv : ∀ (R ER : PowerSeries ℤ), eu * R = ER →
      (2 * E5Z * DeltaZ * d5 0 R = P1Z * P2Z * (a0Z * (2 * d5 0 ER) + X * (a4Z * (2 * d5 1 ER) + a3Z * (2 * d5 2 ER) + a2Z * (2 * d5 3 ER) + a1Z * (2 * d5 4 ER)))) ∧
      (2 * E5Z * DeltaZ * d5 1 R = P1Z * P2Z * (a1Z * (2 * d5 0 ER) + a0Z * (2 * d5 1 ER) + X * (a4Z * (2 * d5 2 ER) + a3Z * (2 * d5 3 ER) + a2Z * (2 * d5 4 ER)))) ∧
      (2 * E5Z * DeltaZ * d5 2 R = P1Z * P2Z * (a2Z * (2 * d5 0 ER) + a1Z * (2 * d5 1 ER) + a0Z * (2 * d5 2 ER) + X * (a4Z * (2 * d5 3 ER) + a3Z * (2 * d5 4 ER)))) ∧
      (2 * E5Z * DeltaZ * d5 4 R = P1Z * P2Z * (a4Z * (2 * d5 0 ER) + a3Z * (2 * d5 1 ER) + a2Z * (2 * d5 2 ER) + a1Z * (2 * d5 3 ER) + a0Z * (2 * d5 4 ER))) := by
    intro R ER hER
    have hmul : ps5 (E5Z * DeltaZ) * R = ps5 (P1Z * P2Z) * (AdjZ * ER) := by
      calc ps5 (E5Z * DeltaZ) * R = (ps5 (P1Z * P2Z) * AdjZ * eu) * R := by rw [hAdj_eu]
        _ = ps5 (P1Z * P2Z) * (AdjZ * (eu * R)) := by ring
        _ = ps5 (P1Z * P2Z) * (AdjZ * ER) := by rw [hER]
    obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := hAdis
    have hdis : ∀ r < 5, E5Z * DeltaZ * d5 r R = P1Z * P2Z * d5 r (AdjZ * ER) := fun r hr => by
      have h := congrArg (d5 r) hmul
      rwa [hd5_ps5_mul r hr, hd5_ps5_mul r hr] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hdis 0 (by omega); rw [hd5_mul AdjZ ER 0 (by omega)] at h
      simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 1 4 = {1, 2, 3, 4} by decide,
        sum_insert, mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self,
        Nat.reduceSub, hA0, hA1, hA2, hA3, hA4] at h; linear_combination 2 * h
    · have h := hdis 1 (by omega); rw [hd5_mul AdjZ ER 1 (by omega)] at h
      simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 2 4 = {2, 3, 4} by decide,
        sum_insert, mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self,
        Nat.reduceSub, Nat.reduceAdd, hA0, hA1, hA2, hA3, hA4] at h; linear_combination 2 * h
    · have h := hdis 2 (by omega); rw [hd5_mul AdjZ ER 2 (by omega)] at h
      simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 3 4 = {3, 4} by decide,
        sum_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true,
        Nat.reduceSub, Nat.reduceAdd, hA0, hA1, hA2, hA3, hA4] at h; linear_combination 2 * h
    · have h := hdis 4 (by omega); rw [hd5_mul AdjZ ER 4 (by omega)] at h
      simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 5 4 = ∅ by decide,
        sum_empty, Nat.reduceSub, hA0, hA1, hA2, hA3, hA4] at h; linear_combination 2 * h
  let D : PowerSeries ℤ := 10 * P1Z ^ 3 * P2Z ^ 3
  let N1 : PowerSeries ℤ := X * E5Z ^ 2 * P1Z ^ 5 + 3 * E5Z ^ 2 * P2Z ^ 5 - 3 * P1Z ^ 3 * P2Z ^ 3
  let N2 : PowerSeries ℤ := E5Z ^ 2 * P2Z ^ 5 - P1Z ^ 3 * P2Z ^ 3 - 3 * X * E5Z ^ 2 * P1Z ^ 5
  have hL1 : (10 * P1Z ^ 3 * P2Z ^ 3) * L1Z = X * E5Z ^ 2 * P1Z ^ 5 + 3 * E5Z ^ 2 * P2Z ^ 5 - 3 * P1Z ^ 3 * P2Z ^ 3 := by linear_combination P1Z ^ 3 * hm1 + 3 * P2Z ^ 3 * hm2
  have hL2 : (10 * P1Z ^ 3 * P2Z ^ 3) * L2Z = E5Z ^ 2 * P2Z ^ 5 - P1Z ^ 3 * P2Z ^ 3 - 3 * X * E5Z ^ 2 * P1Z ^ 5 := by linear_combination -(3 * P1Z ^ 3) * hm1 + P2Z ^ 3 * hm2
  change D * L1Z = N1 at hL1
  change D * L2Z = N2 at hL2
  have h1A_D2 : D ^ 2 * (P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z))) =
      -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * N2)) := by
    calc D ^ 2 * (P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z)))
        = D ^ 2 * -(2 * E5Z ^ 2 * P2Z * (1 + 5 * L2Z)) := by rw [hEq1A]
      _ = -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * (D * L2Z))) := by ring
      _ = -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * N2)) := by rw [hL2]
  have h1B_D2 : D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z))) =
      2 * E5Z ^ 2 * P1Z * D * (D + 5 * N1) := by
    calc D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z)))
        = D ^ 2 * (2 * E5Z ^ 2 * P1Z * (1 + 5 * L1Z)) := by rw [hEq1B]
      _ = 2 * E5Z ^ 2 * P1Z * D * (D + 5 * (D * L1Z)) := by ring
      _ = 2 * E5Z ^ 2 * P1Z * D * (D + 5 * N1) := by rw [hL1]
  have h1C_D2 : D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) -
        X * P1Z ^ 2 * (2 * d5 4 ER1Z)) =
      -(2 * P1Z * P2Z * N2 * (3 * D + 10 * N1)) := by
    calc D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) -
            X * P1Z ^ 2 * (2 * d5 4 ER1Z))
        = D ^ 2 * -(2 * P1Z * P2Z * L2Z * (3 + 10 * L1Z)) := by rw [hEq1C]
      _ = -(2 * P1Z * P2Z * (D * L2Z) * (3 * D + 10 * (D * L1Z))) := by ring
      _ = -(2 * P1Z * P2Z * N2 * (3 * D + 10 * N1)) := by rw [hL1, hL2]
  have h2B_D2 : D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z))) =
      (-(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * N1)) + 10 * P2Z ^ 2 * G13 * D ^ 2) := by
    have h := congrArg (D ^ 2 * ·) hEq2B
    calc D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z)))
        = D ^ 2 * -(2 * E5Z ^ 2 * P1Z * (2 + 5 * L1Z)) + 10 * P2Z ^ 2 * G13 * D ^ 2 := by linear_combination h
      _ = -(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * (D * L1Z))) + 10 * P2Z ^ 2 * G13 * D ^ 2 := by ring
      _ = -(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * N1)) + 10 * P2Z ^ 2 * G13 * D ^ 2 := by rw [hL1]
  have h2C_D2 : D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z)) =
      5 * X * E5Z ^ 4 * D ^ 2 - P1Z * P2Z * (N1 - N2) * (D + 5 * (N1 - N2)) -
        20 * X * P1Z ^ 2 * G13 * D ^ 2 := by
    have h := congrArg (D ^ 2 * ·) hEq2C
    calc D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z))
        = 5 * X * E5Z ^ 4 * D ^ 2 -
            P1Z * P2Z * (D * L1Z - D * L2Z) * (D + 5 * (D * L1Z - D * L2Z)) -
            20 * X * P1Z ^ 2 * G13 * D ^ 2 := by linear_combination h
      _ = _ := by rw [hL1, hL2]
  have h2D1_D2 : D ^ 2 * (P2Z ^ 2 * (2 * d5 1 ER2Z)) =
      (10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13) * D ^ 2 := by
    rw [hEq2D1]; ring
  obtain ⟨_, hR1_1_inv, hR1_2_inv, hR1_4_inv⟩ := hinv R1Z ER1Z hER1
  obtain ⟨hR2_0_inv, _, hR2_2_inv, hR2_4_inv⟩ := hinv R2Z ER2Z hER2
  have h200_D2 : D ^ 2 = (100 : PowerSeries ℤ) * (P1Z ^ 6 * P2Z ^ 6) := by dsimp only [D]; ring
  have hR1_1 : d5 1 R1Z = BZ * (-2 * L1Z + 3 * L2Z) := by
    have hstep : D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 1 R1Z)) =
        P1Z ^ 2 * P2Z * ((P2Z ^ 7 + 2 * X * P1Z ^ 5 * P2Z ^ 2) *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) -
              X * P1Z ^ 2 * (2 * d5 4 ER1Z))) +
          (5 * X * P1Z ^ 3 * P2Z ^ 4) *
            (D ^ 2 * (P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z)))) +
          (3 * X * P1Z ^ 2 * P2Z ^ 5 + X ^ 2 * P1Z ^ 7) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z))))) := by
      rw [hR1_1_inv]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h1C_D2, h1A_D2, h1B_D2] at hstep
    have hpoly : P1Z ^ 2 * P2Z * ((P2Z ^ 7 + 2 * X * P1Z ^ 5 * P2Z ^ 2) *
            -(2 * P1Z * P2Z * N2 * (3 * D + 10 * N1)) +
          (5 * X * P1Z ^ 3 * P2Z ^ 4) * -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * N2)) +
          (3 * X * P1Z ^ 2 * P2Z ^ 5 + X ^ 2 * P1Z ^ 7) *
            (2 * E5Z ^ 2 * P1Z * D * (D + 5 * N1))) =
        2 * E5Z ^ 2 * DeltaZ * P2Z * D * (-2 * N1 + 3 * N2) := by
      dsimp only [D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * d5 1 R1Z) =
        (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * (BZ * (-2 * L1Z + 3 * L2Z))) := by
      calc (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * d5 1 R1Z)
          = D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 1 R1Z)) := by rw [h200_D2]; ring
        _ = 2 * E5Z ^ 2 * DeltaZ * P2Z * D * (-2 * (D * L1Z) + 3 * (D * L2Z)) := by rw [hstep, hL1, hL2]
        _ = D ^ 2 * (2 * E5Z * DeltaZ * P2Z * ((P1Z * BZ) * (-2 * L1Z + 3 * L2Z))) := by rw [hPB]; ring
        _ = (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * (BZ * (-2 * L1Z + 3 * L2Z))) := by
            rw [h200_D2]; ring
    have hu : IsUnit (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7) :=
      ((hE5u.mul hDeltau).mul (hP1u.pow 7)).mul (hP2u.pow 7)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  have hR1_2 : d5 2 R1Z = CZ * (-1 - 3 * L1Z - 2 * L2Z) := by
    have hstep : D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 2 R1Z)) =
        P1Z * P2Z ^ 2 * ((2 * P1Z ^ 2 * P2Z ^ 5 - X * P1Z ^ 7) *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) -
              X * P1Z ^ 2 * (2 * d5 4 ER1Z))) +
          (P2Z ^ 7 - 3 * X * P1Z ^ 5 * P2Z ^ 2) *
            (D ^ 2 * (P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z)))) +
          (5 * X * P1Z ^ 4 * P2Z ^ 3) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z))))) := by
      rw [hR1_2_inv]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h1C_D2, h1A_D2, h1B_D2] at hstep
    have hpoly : P1Z * P2Z ^ 2 * ((2 * P1Z ^ 2 * P2Z ^ 5 - X * P1Z ^ 7) *
            -(2 * P1Z * P2Z * N2 * (3 * D + 10 * N1)) +
          (P2Z ^ 7 - 3 * X * P1Z ^ 5 * P2Z ^ 2) * -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * N2)) +
          (5 * X * P1Z ^ 4 * P2Z ^ 3) * (2 * E5Z ^ 2 * P1Z * D * (D + 5 * N1))) =
        2 * E5Z ^ 2 * DeltaZ * P1Z * D * (-D - 3 * N1 - 2 * N2) := by
      dsimp only [D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * d5 2 R1Z) =
        (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * (CZ * (-1 - 3 * L1Z - 2 * L2Z))) := by
      calc (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * d5 2 R1Z)
          = D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 2 R1Z)) := by rw [h200_D2]; ring
        _ = 2 * E5Z ^ 2 * DeltaZ * P1Z * D * (-D - 3 * (D * L1Z) - 2 * (D * L2Z)) := by rw [hstep, hL1, hL2]
        _ = D ^ 2 * (2 * E5Z * DeltaZ * P1Z * ((P2Z * CZ) * (-1 - 3 * L1Z - 2 * L2Z))) := by rw [hPC]; ring
        _ = (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7 * (CZ * (-1 - 3 * L1Z - 2 * L2Z))) := by
            rw [h200_D2]; ring
    have hu : IsUnit (E5Z * DeltaZ * P1Z ^ 7 * P2Z ^ 7) :=
      ((hE5u.mul hDeltau).mul (hP1u.pow 7)).mul (hP2u.pow 7)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  have hR1_4 : eu * d5 4 R1Z = -(E5Z ^ 4) := by
    have hstep : D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 4 R1Z)) =
        P1Z ^ 2 * P2Z ^ 2 * ((5 * P1Z ^ 3 * P2Z ^ 3) *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER1Z) + P2Z ^ 2 * (2 * d5 1 ER1Z) -
              X * P1Z ^ 2 * (2 * d5 4 ER1Z))) +
          (2 * P1Z * P2Z ^ 5 - X * P1Z ^ 6) *
            (D ^ 2 * (P1Z * (P2Z * (2 * d5 2 ER1Z) - P1Z * (2 * d5 1 ER1Z)))) +
          (P2Z ^ 6 + 2 * X * P1Z ^ 5 * P2Z) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER1Z) + P2Z * (2 * d5 4 ER1Z))))) := by
      rw [hR1_4_inv]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h1C_D2, h1A_D2, h1B_D2] at hstep
    have hpoly : P1Z ^ 2 * P2Z ^ 2 * ((5 * P1Z ^ 3 * P2Z ^ 3) * -(2 * P1Z * P2Z * N2 * (3 * D + 10 * N1)) +
          (2 * P1Z * P2Z ^ 5 - X * P1Z ^ 6) * -(2 * E5Z ^ 2 * P2Z * D * (D + 5 * N2)) +
          (P2Z ^ 6 + 2 * X * P1Z ^ 5 * P2Z) * (2 * E5Z ^ 2 * P1Z * D * (D + 5 * N1))) =
        -(2 * E5Z ^ 4 * DeltaZ * D ^ 2) := by
      dsimp only [D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 6 * (eu * d5 4 R1Z)) =
        (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 6 * -(E5Z ^ 4)) := by
      rw [← hEPP]
      calc (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 6 * (E5Z * P1Z * P2Z * d5 4 R1Z))
          = D ^ 2 * (P1Z * P2Z * (2 * E5Z * DeltaZ * d5 4 R1Z)) := by rw [h200_D2]; ring
        _ = -(2 * E5Z ^ 4 * DeltaZ * D ^ 2) := hstep
        _ = (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 6 * -(E5Z ^ 4)) := by rw [h200_D2]; ring
    have hu : IsUnit (DeltaZ * P1Z ^ 6 * P2Z ^ 6) :=
      (hDeltau.mul (hP1u.pow 6)).mul (hP2u.pow 6)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  have hR2_0 : d5 0 R2Z = AZ * (-2 * L1Z + 5 * L2Z) := by
    have hstep : D ^ 2 * (P1Z ^ 2 * P2Z ^ 2 * (2 * E5Z * DeltaZ * d5 0 R2Z)) =
        P1Z ^ 2 * P2Z * (P2Z * a0Z *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z))) +
          P1Z * (X * a4Z) * (D ^ 2 * (P2Z ^ 2 * (2 * d5 1 ER2Z))) +
          P2Z * (X * a2Z) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z))))) := by
      rw [hR2_0_inv, hEq2A]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h2C_D2, h2D1_D2, h2B_D2] at hstep
    have hpoly : P1Z ^ 2 * P2Z * (P2Z * a0Z *
            (5 * X * E5Z ^ 4 * D ^ 2 - P1Z * P2Z * (N1 - N2) * (D + 5 * (N1 - N2)) -
              20 * X * P1Z ^ 2 * G13 * D ^ 2) +
          P1Z * (X * a4Z) * ((10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13) * D ^ 2) +
          P2Z * (X * a2Z) * (-(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * N1)) + 10 * P2Z ^ 2 * G13 * D ^ 2)) =
        2 * E5Z ^ 2 * DeltaZ * P2Z ^ 3 * D * (-2 * N1 + 5 * N2) := by
      dsimp only [a0Z, a2Z, a4Z, D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 8 * P2Z ^ 8 * d5 0 R2Z) =
        (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 8 * P2Z ^ 8 * (AZ * (-2 * L1Z + 5 * L2Z))) := by
      calc (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 8 * P2Z ^ 8 * d5 0 R2Z)
          = D ^ 2 * (P1Z ^ 2 * P2Z ^ 2 * (2 * E5Z * DeltaZ * d5 0 R2Z)) := by rw [h200_D2]; ring
        _ = 2 * E5Z ^ 2 * DeltaZ * P2Z ^ 3 * D * (-2 * (D * L1Z) + 5 * (D * L2Z)) := by rw [hstep, hL1, hL2]
        _ = D ^ 2 * (2 * E5Z * DeltaZ * P2Z ^ 2 * ((P1Z ^ 2 * AZ) * (-2 * L1Z + 5 * L2Z))) := by rw [hPA]; ring
        _ = (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 8 * P2Z ^ 8 * (AZ * (-2 * L1Z + 5 * L2Z))) := by
            rw [h200_D2]; ring
    have hu : IsUnit (E5Z * DeltaZ * P1Z ^ 8 * P2Z ^ 8) :=
      ((hE5u.mul hDeltau).mul (hP1u.pow 8)).mul (hP2u.pow 8)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  have hR2_2 : d5 2 R2Z = -(CZ * (L1Z - L2Z)) := by
    have hstep : D ^ 2 * (P2Z ^ 2 * (2 * E5Z * DeltaZ * d5 2 R2Z)) =
        P1Z * P2Z * (P2Z ^ 2 * (2 * P1Z * P2Z ^ 5 - X * P1Z ^ 6) *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z))) +
          a1Z * (D ^ 2 * (P2Z ^ 2 * (2 * d5 1 ER2Z))) +
          P2Z ^ 2 * (5 * X * P1Z ^ 3 * P2Z ^ 3) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z))))) := by
      rw [hR2_2_inv, hEq2A]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h2C_D2, h2D1_D2, h2B_D2] at hstep
    have hpoly : P1Z * P2Z * (P2Z ^ 2 * (2 * P1Z * P2Z ^ 5 - X * P1Z ^ 6) *
            (5 * X * E5Z ^ 4 * D ^ 2 - P1Z * P2Z * (N1 - N2) * (D + 5 * (N1 - N2)) -
              20 * X * P1Z ^ 2 * G13 * D ^ 2) +
          a1Z * ((10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13) * D ^ 2) +
          P2Z ^ 2 * (5 * X * P1Z ^ 3 * P2Z ^ 3) *
            (-(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * N1)) + 10 * P2Z ^ 2 * G13 * D ^ 2)) =
        -(2 * E5Z ^ 2 * DeltaZ * P2Z * D * (N1 - N2)) := by
      dsimp only [a1Z, D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 6 * P2Z ^ 8 * d5 2 R2Z) =
        (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 6 * P2Z ^ 8 * -(CZ * (L1Z - L2Z))) := by
      calc (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 6 * P2Z ^ 8 * d5 2 R2Z)
          = D ^ 2 * (P2Z ^ 2 * (2 * E5Z * DeltaZ * d5 2 R2Z)) := by rw [h200_D2]; ring
        _ = -(2 * E5Z ^ 2 * DeltaZ * P2Z * D * (D * L1Z - D * L2Z)) := by rw [hstep, hL1, hL2]
        _ = D ^ 2 * (-(2 * E5Z * DeltaZ * P2Z * ((P2Z * CZ) * (L1Z - L2Z)))) := by rw [hPC]; ring
        _ = (200 : PowerSeries ℤ) * (E5Z * DeltaZ * P1Z ^ 6 * P2Z ^ 8 * -(CZ * (L1Z - L2Z))) := by
            rw [h200_D2]; ring
    have hu : IsUnit (E5Z * DeltaZ * P1Z ^ 6 * P2Z ^ 8) :=
      ((hE5u.mul hDeltau).mul (hP1u.pow 6)).mul (hP2u.pow 8)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  have hR2_4 : eu * d5 4 R2Z = -(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13 := by
    have hstep : D ^ 2 * (P1Z * P2Z ^ 3 * (2 * E5Z * DeltaZ * d5 4 R2Z)) =
        P1Z ^ 2 * P2Z ^ 2 * (P2Z ^ 2 * (5 * P1Z ^ 3 * P2Z ^ 3) *
            (D ^ 2 * (P1Z * P2Z * (2 * d5 0 ER2Z) - X * P1Z ^ 2 * (2 * d5 4 ER2Z))) +
          a3Z * (D ^ 2 * (P2Z ^ 2 * (2 * d5 1 ER2Z))) +
          P2Z ^ 2 * (P2Z ^ 6 + 2 * X * P1Z ^ 5 * P2Z) *
            (D ^ 2 * (P2Z * (P1Z * (2 * d5 3 ER2Z) + P2Z * (2 * d5 4 ER2Z))))) := by
      rw [hR2_4_inv, hEq2A]; dsimp only [a0Z, a1Z, a2Z, a3Z, a4Z]; ring
    rw [h2C_D2, h2D1_D2, h2B_D2] at hstep
    have hpoly : P1Z ^ 2 * P2Z ^ 2 * (P2Z ^ 2 * (5 * P1Z ^ 3 * P2Z ^ 3) *
            (5 * X * E5Z ^ 4 * D ^ 2 - P1Z * P2Z * (N1 - N2) * (D + 5 * (N1 - N2)) -
              20 * X * P1Z ^ 2 * G13 * D ^ 2) +
          a3Z * ((10 * X * E5Z ^ 4 - 10 * X * P1Z ^ 2 * G13) * D ^ 2) +
          P2Z ^ 2 * (P2Z ^ 6 + 2 * X * P1Z ^ 5 * P2Z) *
            (-(2 * E5Z ^ 2 * P1Z * D * (2 * D + 5 * N1)) + 10 * P2Z ^ 2 * G13 * D ^ 2)) =
        2 * DeltaZ * P2Z ^ 2 * (-(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13) * D ^ 2 := by
      dsimp only [a3Z, D, N1, N2, DeltaZ]; ring
    rw [hpoly] at hstep
    have hstep2 : (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 8 * (eu * d5 4 R2Z)) =
        (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 8 * (-(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13)) := by
      rw [← hEPP]
      calc (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 8 * (E5Z * P1Z * P2Z * d5 4 R2Z))
          = D ^ 2 * (P1Z * P2Z ^ 3 * (2 * E5Z * DeltaZ * d5 4 R2Z)) := by rw [h200_D2]; ring
        _ = 2 * DeltaZ * P2Z ^ 2 * (-(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13) * D ^ 2 := hstep
        _ = (200 : PowerSeries ℤ) * (DeltaZ * P1Z ^ 6 * P2Z ^ 8 * (-(2 * E5Z ^ 4) + 5 * P1Z ^ 2 * G13)) := by
            rw [h200_D2]; ring
    have hu : IsUnit (DeltaZ * P1Z ^ 6 * P2Z ^ 8) :=
      (hDeltau.mul (hP1u.pow 6)).mul (hP2u.pow 8)
    exact hu.mul_left_cancel (psZ_cancel_200 hstep2)
  exact ⟨hR1_1, hR1_2, hR1_4, hR2_0, hR2_2, hR2_4⟩

def H1 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  E5 * P1 * P2 = eu ∧
  P1 * d5 0 eu = E5 * P2 ∧ d5 1 eu = -E5 ∧ P2 * d5 2 eu = -(E5 * P1) ∧ d5 3 eu = 0 ∧ d5 4 eu = 0

def H2 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let A := E5 * P2 * (Ring.inverse P1) ^ 2
  let B := E5 * Ring.inverse P1
  let C' := E5 * Ring.inverse P2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let M1 : PowerSeries ℤ := mk fun n => Mω 1 5 n - Mω 4 5 n
  let M2 : PowerSeries ℤ := mk fun n => Mω 2 5 n - Mω 3 5 n
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  (E5 * P1 * P2 = eu ∧ P1 * d5 0 eu = E5 * P2 ∧ d5 1 eu = -E5 ∧ P2 * d5 2 eu = -(E5 * P1) ∧ d5 3 eu = 0 ∧ d5 4 eu = 0) →
  (∀ n : ℕ, Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 2 * Mω 3 5 (5 * n + 4) - 2 * Mω 2 5 (5 * n + 4)) ∧
  P2 ^ 3 * (L1 - 3 * L2) = X * E5 ^ 2 * P1 ^ 2 ∧
  P1 ^ 3 * (3 * L1 + L2 + 1) = E5 ^ 2 * P2 ^ 2 ∧
  eu * d5 4 M1 = 4 * E5 ^ 4 ∧
  d5 2 M1 = 2 * C' * (L1 - L2) ∧
  d5 0 M1 = -(A * L1) ∧
  d5 1 M2 = B * (L1 - 4 * L2) ∧
  d5 2 M2 = C' * (-6 * L1 + L2 - 2)

def H3 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let R1 : PowerSeries ℤ := mk fun n => NT 1 5 n - NT 4 5 n
  let R2 : PowerSeries ℤ := mk fun n => NT 2 5 n - NT 3 5 n
  let ER1 := eu * R1
  let ER2 := eu * R2
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  (E5 * P1 * P2 = eu ∧ P1 * d5 0 eu = E5 * P2 ∧ d5 1 eu = -E5 ∧ P2 * d5 2 eu = -(E5 * P1) ∧ d5 3 eu = 0 ∧ d5 4 eu = 0) →
  P1 * (P2 * (2 * d5 2 ER1) - P1 * (2 * d5 1 ER1)) = -(2 * E5 ^ 2 * P2 * (1 + 5 * L2)) ∧
  P2 * (P1 * (2 * d5 3 ER1) + P2 * (2 * d5 4 ER1)) = 2 * E5 ^ 2 * P1 * (1 + 5 * L1) ∧
  P1 * P2 * (2 * d5 0 ER1) + P2 ^ 2 * (2 * d5 1 ER1) - X * P1 ^ 2 * (2 * d5 4 ER1) = -(2 * P1 * P2 * L2 * (3 + 10 * L1)) ∧
  2 * d5 2 ER2 = 0 ∧
  ∃ G13 : PowerSeries ℤ,
    P2 * (P1 * (2 * d5 3 ER2) + P2 * (2 * d5 4 ER2)) - 10 * P2 ^ 2 * G13 = -(2 * E5 ^ 2 * P1 * (2 + 5 * L1)) ∧
    P1 * P2 * (2 * d5 0 ER2) - X * P1 ^ 2 * (2 * d5 4 ER2) + 20 * X * P1 ^ 2 * G13 =
      5 * X * E5 ^ 4 - P1 * P2 * (L1 - L2) * (1 + 5 * (L1 - L2)) ∧
    P2 ^ 2 * (2 * d5 1 ER2) = 10 * X * E5 ^ 4 - 10 * X * P1 ^ 2 * G13

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2005_01272_R2.H2 := by
  intro h1 h2 h3
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let A := E5 * P2 * (Ring.inverse P1) ^ 2
  let B := E5 * Ring.inverse P1
  let C' := E5 * Ring.inverse P2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let M1 : PowerSeries ℤ := mk fun n => Mω 1 5 n - Mω 4 5 n
  let M2 : PowerSeries ℤ := mk fun n => Mω 2 5 n - Mω 3 5 n
  let R1 : PowerSeries ℤ := mk fun n => NT 1 5 n - NT 4 5 n
  let R2 : PowerSeries ℤ := mk fun n => NT 2 5 n - NT 3 5 n
  let ER1 := eu * R1
  let ER2 := eu * R2
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  rcases h2 h1 with ⟨heqc54, hm1, hm2, hM1_4, hM1_2, hM1_0, hM2_1, hM2_2⟩
  rcases h3 h1 with ⟨hEq1A, hEq1B, hEq1C, hEq2A, G13, hEq2B, hEq2C, hEq2D1⟩
  rcases h1 with ⟨hEPP, hE0, hE1, hE2, hE3, hE4⟩
  have heuc : constantCoeff eu = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [eu]; rw [coeff_mk]; decide
  have hE5c : constantCoeff E5 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [E5]; rw [coeff_mk, if_pos (dvd_zero 5), Nat.zero_div, coeff_zero_eq_constantCoeff, heuc]
  have hJ1c : constantCoeff J1 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J1]; rw [coeff_mk]; decide
  have hJ2c : constantCoeff J2 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J2]; rw [coeff_mk]; decide
  have heuu : IsUnit eu := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [heuc]; exact isUnit_one)
  have hE5u : IsUnit E5 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hE5c]; exact isUnit_one)
  have hP1c : constantCoeff P1 = 1 := by
    have h1 := congrArg constantCoeff (Ring.inverse_mul_cancel E5 hE5u)
    rw [map_mul, hE5c, mul_one, map_one] at h1
    dsimp only [P1]; rw [map_mul, h1, hJ1c, one_mul]
  have hP2c : constantCoeff P2 = 1 := by
    have h1 := congrArg constantCoeff (Ring.inverse_mul_cancel E5 hE5u)
    rw [map_mul, hE5c, mul_one, map_one] at h1
    dsimp only [P2]; rw [map_mul, h1, hJ2c, one_mul]
  have hP1u : IsUnit P1 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hP1c]; exact isUnit_one)
  have hP2u : IsUnit P2 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hP2c]; exact isUnit_one)
  have hPA : P1 ^ 2 * A = E5 * P2 := by
    dsimp only [A]
    calc P1 ^ 2 * (E5 * P2 * Ring.inverse P1 ^ 2) = E5 * P2 * (Ring.inverse P1 * P1) ^ 2 := by ring
      _ = E5 * P2 := by rw [Ring.inverse_mul_cancel P1 hP1u, one_pow, mul_one]
  have hPB : P1 * B = E5 := by
    dsimp only [B]
    calc P1 * (E5 * Ring.inverse P1) = E5 * (Ring.inverse P1 * P1) := by ring
      _ = E5 := by rw [Ring.inverse_mul_cancel P1 hP1u, mul_one]
  have hPC : P2 * C' = E5 := by
    dsimp only [C']
    calc P2 * (E5 * Ring.inverse P2) = E5 * (Ring.inverse P2 * P2) := by ring
      _ = E5 := by rw [Ring.inverse_mul_cancel P2 hP2u, mul_one]
  have hR := mod5_rank_core eu E5 P1 P2 L1 L2 A B C' R1 R2 ER1 ER2 G13 rfl rfl
    hE5u hP1u hP2u hP2c hPA hPB hPC hEPP hE0 hE1 hE2 hE3 hE4 hm1 hm2
    hEq1A hEq1B hEq1C hEq2A hEq2B hEq2C hEq2D1
  obtain ⟨hR1_1, hR1_2, hR1_4, hR2_0, hR2_2, hR2_4⟩ := hR
  change d5 1 R1 = B * (-2 * L1 + 3 * L2) at hR1_1
  change d5 2 R1 = C' * (-1 - 3 * L1 - 2 * L2) at hR1_2
  change eu * d5 4 R1 = -(E5 ^ 4) at hR1_4
  change d5 0 R2 = A * (-2 * L1 + 5 * L2) at hR2_0
  change d5 2 R2 = -(C' * (L1 - L2)) at hR2_2
  change eu * d5 4 R2 = -(2 * E5 ^ 4) + 5 * P1 ^ 2 * G13 at hR2_4
  change eu * d5 4 M1 = 4 * E5 ^ 4 at hM1_4
  change d5 2 M1 = 2 * C' * (L1 - L2) at hM1_2
  change d5 0 M1 = -(A * L1) at hM1_0
  change d5 1 M2 = B * (L1 - 4 * L2) at hM2_1
  change d5 2 M2 = C' * (-6 * L1 + L2 - 2) at hM2_2
  intro n
  refine ⟨heqc54 n, ?_, ?_, ?_, ?_⟩
  · -- concr504 (`i ∈ {0, 4}`)
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h5 : d5 0 M1 + 2 * d5 0 R2 = C 5 * (A * (-L1 + 2 * L2)) := by
        simp only [map_ofNat]; linear_combination hM1_0 + 2 * hR2_0
      have hc := congrArg (coeff n) h5
      rw [show (2 : PowerSeries ℤ) * d5 0 R2 = C 2 * d5 0 R2 from rfl] at hc
      simp only [map_add, coeff_C_mul, d5, M1, R2, coeff_mk] at hc
      rw [Int.modEq_zero_iff_dvd]; exact ⟨coeff n (A * (-L1 + 2 * L2)), by linarith⟩
    · rcases heuu with ⟨u, hu⟩
      have h5 : (u : PowerSeries ℤ) * (d5 4 M1 + 2 * d5 4 R2) = C 5 * (2 * P1 ^ 2 * G13) := by
        rw [hu]; simp only [map_ofNat]; linear_combination hM1_4 + 2 * hR2_4
      have h5' : d5 4 M1 + 2 * d5 4 R2 = C 5 * (((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (2 * P1 ^ 2 * G13)) := by
        have hm := congrArg (fun x => ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * x) h5
        rw [← mul_assoc, Units.inv_mul, one_mul] at hm; linear_combination hm
      have hc := congrArg (coeff n) h5'
      rw [show (2 : PowerSeries ℤ) * d5 4 R2 = C 2 * d5 4 R2 from rfl] at hc
      simp only [map_add, coeff_C_mul, d5, M1, R2, coeff_mk] at hc
      rw [Int.modEq_zero_iff_dvd]; exact ⟨coeff n (((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (2 * P1 ^ 2 * G13)), by linarith⟩
  · -- eqcr52
    have h0 : d5 2 M1 + 2 * d5 2 R2 = 0 := by linear_combination hM1_2 + 2 * hR2_2
    have hc := congrArg (coeff n) h0
    rw [show (2 : PowerSeries ℤ) * d5 2 R2 = C 2 * d5 2 R2 from rfl] at hc
    simp only [map_add, map_zero, coeff_C_mul, d5, M1, R2, coeff_mk] at hc; linarith
  · -- conrc512 (`i ∈ {1, 2}`)
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h5 : d5 1 R1 + 2 * d5 1 M2 = C 5 * (-(B * L2)) := by
        simp only [map_ofNat]; linear_combination hR1_1 + 2 * hM2_1
      have hc := congrArg (coeff n) h5
      rw [show (2 : PowerSeries ℤ) * d5 1 M2 = C 2 * d5 1 M2 from rfl] at hc
      simp only [map_add, coeff_C_mul, d5, M2, R1, coeff_mk] at hc
      rw [Int.modEq_zero_iff_dvd]; exact ⟨coeff n (-(B * L2)), by linarith⟩
    · have h5 : d5 2 R1 + 2 * d5 2 M2 = C 5 * (C' * (-1 - 3 * L1)) := by
        simp only [map_ofNat]; linear_combination hR1_2 + 2 * hM2_2
      have hc := congrArg (coeff n) h5
      rw [show (2 : PowerSeries ℤ) * d5 2 M2 = C 2 * d5 2 M2 from rfl] at hc
      simp only [map_add, coeff_C_mul, d5, M2, R1, coeff_mk] at hc
      rw [Int.modEq_zero_iff_dvd]; exact ⟨coeff n (C' * (-1 - 3 * L1)), by linarith⟩
  · -- eqcr54
    have hsum : eu * (d5 4 M1 + 4 * d5 4 R1) = eu * 0 := by
      rw [mul_zero]; linear_combination hM1_4 + 4 * hR1_4
    have h0 := heuu.mul_left_cancel hsum
    have hc := congrArg (coeff n) h0
    rw [show (4 : PowerSeries ℤ) * d5 4 R1 = C 4 * d5 4 R1 from rfl] at hc
    simp only [map_add, map_zero, coeff_C_mul, d5, M1, R1, coeff_mk] at hc; linarith

end OMA.R_arxiv_2005_01272_R2_H2_R1
