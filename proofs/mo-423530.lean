import OMAStatements.S_mo_423530
import Mathlib.Tactic
import Mathlib.Algebra.Ring.MinimalAxioms

open OMA.S_mo_423530

namespace OMA.P_mo_423530

lemma sumNat_int_eq (n : Nat) (g : Nat → Int) :
    sumNat 0 (· + ·) n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, Finset.sum_range_succ, ih]

lemma sumNat_ring_eq {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    sumNat (0 : R) (· + ·) n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, Finset.sum_range_succ, ih]

lemma powMon_ring_eq {R : Type} [CommRing R] (x : R) (k : Nat) :
    powMon (1 : R) (· * ·) x k = x ^ k := by
  induction k with
  | zero => simp [powMon]
  | succ k ih => simp [powMon, pow_succ, ih]

lemma nsmul_ring_eq {R : Type} [CommRing R] (n : Nat) (x : R) :
    zsmulGrp.nsmul (0 : R) (· + ·) x n = (n : R) * x := by
  induction n with
  | zero => simp [zsmulGrp.nsmul]
  | succ n ih =>
    simp [zsmulGrp.nsmul, ih]
    push_cast
    ring

lemma zsmulGrp_ring_eq {R : Type} [CommRing R] (z : Int) (x : R) :
    zsmulGrp (0 : R) (· + ·) (- ·) z x = (z : R) * x := by
  cases z with
  | ofNat n =>
    simp [zsmulGrp, nsmul_ring_eq]
  | negSucc n =>
    simp only [zsmulGrp, nsmul_ring_eq, Int.negSucc_eq]
    push_cast
    ring

lemma nakagawaBasisMul_zero_left (n : Nat) (F : Nat → Int) (j : Nat) :
    nakagawaBasisMul n F 0 j = basisVec j := by
  simp [nakagawaBasisMul]

lemma nakagawaBasisMul_zero_right (n : Nat) (F : Nat → Int) (i : Nat) :
    nakagawaBasisMul n F i 0 = basisVec i := by
  by_cases hi : i = 0
  · subst hi; simp [nakagawaBasisMul]
  · simp [nakagawaBasisMul, hi]

lemma nakagawaBasisMul_comm (n : Nat) (F : Nat → Int) (i j : Nat) :
    nakagawaBasisMul n F i j = nakagawaBasisMul n F j i := by
  by_cases hi : i = 0
  · subst hi; simp [nakagawaBasisMul_zero_left, nakagawaBasisMul_zero_right]
  · by_cases hj : j = 0
    · subst hj; simp [nakagawaBasisMul_zero_left, nakagawaBasisMul_zero_right]
    · by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · have heq : i = j := le_antisymm hij hji
          subst heq; rfl
        · simp [nakagawaBasisMul, hi, hj, hij, hji]
      · have hji : j ≤ i := le_of_not_ge hij
        simp [nakagawaBasisMul, hi, hj, hij, hji]

lemma part1_proof (n : Nat) (F : Nat → Int) (u v : Nat → Int) (hn : 2 ≤ n) :
    (∀ k, k < n → nakagawaMul n F nakagawaOne u k = u k) ∧
    (∀ k, k < n → nakagawaMul n F u nakagawaOne k = u k) ∧
    (∀ k, k < n → nakagawaMul n F u v k = nakagawaMul n F v u k) := by
  have hcomm : ∀ k, k < n → nakagawaMul n F u v k = nakagawaMul n F v u k := by
    intro k _
    simp only [nakagawaMul, sumNat_int_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [nakagawaBasisMul_comm]
    ring
  have hlunit : ∀ w : Nat → Int, ∀ k, k < n → nakagawaMul n F nakagawaOne w k = w k := by
    intro w k hk
    simp only [nakagawaMul, sumNat_int_eq]
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [nakagawaOne, basisVec, ↓reduceIte, one_mul, nakagawaBasisMul_zero_left]
      have hkmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro hkn; exact absurd hkmem hkn
    · intro i _ hi0
      simp [nakagawaOne, basisVec, hi0]
    · intro h0n; exact absurd h0 h0n
  refine ⟨hlunit u, ?_, hcomm⟩
  intro k hk
  have hc : nakagawaMul n F u nakagawaOne k = nakagawaMul n F nakagawaOne u k := by
    simp only [nakagawaMul, sumNat_int_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [nakagawaBasisMul_comm]
    ring
  rw [hc, hlunit u k hk]

def omegaR {R : Type} [CommRing R] (F : Nat → Int) (θ : R) (k : Nat) : R :=
  if k = 0 then 1 else ∑ r ∈ Finset.range k, (F r : R) * θ ^ (k - r)

def bigOmegaR {R : Type} [CommRing R] (F : Nat → Int) (θ : R) (k : Nat) : R :=
  ∑ r ∈ Finset.range k, (F r : R) * θ ^ (k - r)

lemma nakagawaOmega_eq_omegaR {R : Type} [CommRing R] (F : Nat → Int) (θ : R) (k : Nat) :
    nakagawaOmega (0 : R) (1 : R) (· + ·) (- ·) (· * ·) F θ k = omegaR F θ k := by
  by_cases hk : k = 0
  · simp [nakagawaOmega, omegaR, hk]
  · simp [nakagawaOmega, omegaR, hk, sumNat_ring_eq, zsmulGrp_ring_eq, powMon_ring_eq]

lemma omegaR_eq_bigOmegaR {R : Type} [CommRing R] (F : Nat → Int) (θ : R) {k : Nat} (hk : k ≠ 0) :
    omegaR F θ k = bigOmegaR F θ k := by
  simp [omegaR, bigOmegaR, hk]

lemma bigOmegaR_mul_identity {R : Type} [CommRing R] (F : Nat → Int) (θ : R)
    {i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    bigOmegaR F θ i * bigOmegaR F θ j =
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k) -
      (∑ k ∈ Finset.Ico 1 (i + 1), (F (i + j - k) : R) * bigOmegaR F θ k) := by
  have hsplit :
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k) =
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
        ∑ b ∈ Finset.range j, ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) +
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
        ∑ b ∈ Finset.Ico j k, ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hjk : j ≤ k := by
      rw [Finset.mem_Ico] at hk
      omega
    rw [bigOmegaR, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hjk]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun b _ => by ring
  have hpart1 :
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
        ∑ b ∈ Finset.range j, ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) =
      bigOmegaR F θ i * bigOmegaR F θ j := by
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.range j,
        (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
          ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) =
        (∑ r ∈ Finset.range i, (F r : R) * θ ^ (i - r)) * ((F b : R) * θ ^ (j - b)) := by
      intro b hb
      have hbj : b < j := Finset.mem_range.mp hb
      have hrefl :
          (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
            ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) =
          ∑ r ∈ Finset.Ico 0 i, ((F r : R) * θ ^ (i - r)) * ((F b : R) * θ ^ (j - b)) := by
        refine Finset.sum_nbij' (fun k => i + j - k) (fun r => i + j - r) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hexp : k - b = (i - (i + j - k)) + (j - b) := by omega
          rw [hexp, pow_add]
          ring
      rw [hrefl, Nat.Ico_zero_eq_range, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rfl
  have hpart2 :
      (∑ k ∈ Finset.Ico (j + 1) (i + j + 1),
        ∑ b ∈ Finset.Ico j k, ((F (i + j - k) : R) * (F b : R)) * θ ^ (k - b)) =
      ∑ k ∈ Finset.Ico 1 (i + 1), (F (i + j - k) : R) * bigOmegaR F θ k := by
    rw [Finset.sum_sigma']
    have hrhs : (∑ k ∈ Finset.Ico 1 (i + 1), (F (i + j - k) : R) * bigOmegaR F θ k) =
        ∑ y ∈ (Finset.Ico 1 (i + 1)).sigma (fun k => Finset.range k),
          (F (i + j - y.1) : R) * ((F y.2 : R) * θ ^ (y.1 - y.2)) := by
      simp_rw [bigOmegaR, Finset.mul_sum]
      rw [Finset.sum_sigma']
    rw [hrhs]
    refine Finset.sum_nbij'
      (fun x => ⟨i + j - x.2, i + j - x.1⟩)
      (fun y => ⟨i + j - y.2, i + j - y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy ⊢
      omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hx
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hx
      have h1 : i + j - (i + j - x.2) = x.2 := by omega
      have h2 : (i + j - x.2) - (i + j - x.1) = x.1 - x.2 := by omega
      rw [h1, h2]
      ring
  rw [hsplit, hpart1, hpart2, add_sub_cancel_right]

lemma bigOmegaR_ge_n {R : Type} [CommRing R] (F : Nat → Int) (θ : R) {n : Nat}
    (hrel : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) = 0) (d : Nat) :
    bigOmegaR F θ (n + d) =
      (if d = 0 then -(F n : R) else 0) +
      ∑ s ∈ Finset.Ico (n + 1) (n + d), (F s : R) * θ ^ (n + d - s) := by
  by_cases hd : d = 0
  · subst hd
    simp only [add_zero, ↓reduceIte, Finset.Ico_eq_empty_of_le (Nat.le_succ n), Finset.sum_empty]
    have hsum : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) =
        bigOmegaR F θ n + (F n : R) := by
      rw [Finset.sum_range_succ, bigOmegaR]
      simp
    linear_combination hrel - hsum
  · have hle : n + 1 ≤ n + d := by omega
    rw [bigOmegaR, ← Finset.sum_range_add_sum_Ico _ hle]
    have hfirst : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n + d - r) = 0 := by
      have hmul : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n + d - r) =
          θ ^ d * ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hexp : n + d - r = d + (n - r) := by omega
        rw [hexp, pow_add]
        ring
      rw [hmul, hrel, mul_zero]
    simp [hd, hfirst]

lemma omegaR_basisMul_le {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R)
    (hn : 2 ≤ n)
    (hrel : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) = 0)
    {i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < n) :
    omegaR F θ i * omegaR F θ j =
      ∑ k ∈ Finset.range n, (nakagawaBasisMul n F i j k : R) * omegaR F θ k := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  rw [omegaR_eq_bigOmegaR _ _ hi0, omegaR_eq_bigOmegaR _ _ hj0]
  rw [bigOmegaR_mul_identity F θ hi (by omega)]
  have hrhs_split :
      ∑ k ∈ Finset.range n, (nakagawaBasisMul n F i j k : R) * omegaR F θ k =
      (nakagawaBasisMul n F i j 0 : R) * 1 +
      (∑ k ∈ Finset.Ico 1 n, (nakagawaBasisMul n F i j k : R) * bigOmegaR F θ k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h0' : (nakagawaBasisMul n F i j 0 : R) * omegaR F θ 0 =
        (nakagawaBasisMul n F i j 0 : R) * 1 := by simp [omegaR]
    rw [h0']
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [omegaR_eq_bigOmegaR _ _ (by omega)]
  rw [hrhs_split]
  have hneg_sum :
      ∑ k ∈ Finset.Ico 1 n, (if k ≤ i ∧ i + j ≤ k + n then -(F (i + j - k) : R) else 0) * bigOmegaR F θ k =
      -(∑ k ∈ Finset.Ico (if i + j < n then 1 else max 1 (i + j - n)) (i + 1),
        (F (i + j - k) : R) * bigOmegaR F θ k) := by
    rw [← Finset.sum_neg_distrib]
    have hite : ∀ k ∈ Finset.Ico 1 n,
        (if k ≤ i ∧ i + j ≤ k + n then -(F (i + j - k) : R) else 0) * bigOmegaR F θ k =
        if k ∈ Finset.Ico (if i + j < n then 1 else max 1 (i + j - n)) (i + 1) then
          -((F (i + j - k) : R) * bigOmegaR F θ k) else 0 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hc : k ≤ i ∧ i + j ≤ k + n
      · have hmem : k ∈ Finset.Ico (if i + j < n then 1 else max 1 (i + j - n)) (i + 1) := by
          rw [Finset.mem_Ico]
          split_ifs <;> omega
        simp [hc, hmem]
      · have hmem : ¬ k ∈ Finset.Ico (if i + j < n then 1 else max 1 (i + j - n)) (i + 1) := by
          rw [Finset.mem_Ico]
          split_ifs <;> omega
        simp [hc, hmem]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hk⟩; exact hk
    · intro hk
      by_cases hlt : i + j < n <;> simp only [hlt, ↓reduceIte] at hk ⊢ <;> exact ⟨by omega, hk⟩
  have hpos_sum :
      ∑ k ∈ Finset.Ico 1 n, (if j < k ∧ k < n ∧ k ≤ i + j then (F (i + j - k) : R) else 0) * bigOmegaR F θ k =
      ∑ k ∈ Finset.Ico (j + 1) (min n (i + j + 1)), (F (i + j - k) : R) * bigOmegaR F θ k := by
    have hite : ∀ k ∈ Finset.Ico 1 n,
        (if j < k ∧ k < n ∧ k ≤ i + j then (F (i + j - k) : R) else 0) * bigOmegaR F θ k =
        if k ∈ Finset.Ico (j + 1) (min n (i + j + 1)) then
          (F (i + j - k) : R) * bigOmegaR F θ k else 0 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hc : j < k ∧ k < n ∧ k ≤ i + j
      · have hmem : k ∈ Finset.Ico (j + 1) (min n (i + j + 1)) := by
          rw [Finset.mem_Ico]; omega
        simp [hc, hmem]
      · have hmem : ¬ k ∈ Finset.Ico (j + 1) (min n (i + j + 1)) := by
          rw [Finset.mem_Ico]; omega
        simp [hc, hmem]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hk⟩; exact hk
    · intro hk; exact ⟨by omega, hk⟩
  have hbasis_split : ∀ k ∈ Finset.Ico 1 n,
      (nakagawaBasisMul n F i j k : R) * bigOmegaR F θ k =
      (if j < k ∧ k < n ∧ k ≤ i + j then (F (i + j - k) : R) else 0) * bigOmegaR F θ k +
      (if k ≤ i ∧ i + j ≤ k + n then -(F (i + j - k) : R) else 0) * bigOmegaR F θ k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : k ≠ 0 := by omega
    simp only [nakagawaBasisMul, hi0, hj0, hij, ↓reduceIte, hk0]
    by_cases hc1 : k ≤ i ∧ k + n ≥ i + j
    · have hc2 : ¬ (j < k ∧ k < n ∧ k ≤ i + j) := by omega
      simp [hc1, hc2, show i + j ≤ k + n by omega]
    · have hc1' : ¬ (k ≤ i ∧ i + j ≤ k + n) := by omega
      by_cases hc2 : j < k ∧ k < n ∧ k ≤ i + j
      · simp [hc1, hc1', hc2]
      · simp [hc1, hc1', hc2]
  rw [Finset.sum_congr rfl hbasis_split, Finset.sum_add_distrib, hpos_sum, hneg_sum]
  by_cases hsum_lt : i + j < n
  · have hk0_val : (nakagawaBasisMul n F i j 0 : R) * 1 = 0 := by
      simp [nakagawaBasisMul, hi0, hj0, hij, show ¬ (i + j ≥ n) by omega]
    have hmin : min n (i + j + 1) = i + j + 1 := by omega
    simp [hk0_val, hmin, hsum_lt]
    ring
  · have hge : n ≤ i + j := by omega
    have hk0_val : (nakagawaBasisMul n F i j 0 : R) * 1 = -((F (i + j - n) : R) * (F n : R)) := by
      simp [nakagawaBasisMul, hi0, hj0, hij, hge]
    have hmin : min n (i + j + 1) = n := by omega
    simp only [hmin, hsum_lt, ↓reduceIte, hk0_val]
    have hsplit_pos :
        ∑ k ∈ Finset.Ico (j + 1) (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k =
        ∑ k ∈ Finset.Ico (j + 1) n, (F (i + j - k) : R) * bigOmegaR F θ k +
        ∑ k ∈ Finset.Ico n (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hge_part :
        ∑ k ∈ Finset.Ico n (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k =
        -((F (i + j - n) : R) * (F n : R)) +
        ∑ k ∈ Finset.Ico 1 (max 1 (i + j - n)), (F (i + j - k) : R) * bigOmegaR F θ k := by
      have hshift :
          ∑ k ∈ Finset.Ico n (i + j + 1), (F (i + j - k) : R) * bigOmegaR F θ k =
          ∑ d ∈ Finset.range (i + j + 1 - n), (F (i + j - (n + d)) : R) * bigOmegaR F θ (n + d) := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hshift]
      simp only [bigOmegaR_ge_n F θ hrel, mul_add, Finset.sum_add_distrib]
      have hd0 :
          ∑ d ∈ Finset.range (i + j + 1 - n),
            (F (i + j - (n + d)) : R) * (if d = 0 then -(F n : R) else 0) =
          -((F (i + j - n) : R) * (F n : R)) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0; simp [hd0]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      have hrem :
          ∑ d ∈ Finset.range (i + j + 1 - n),
            (F (i + j - (n + d)) : R) * ∑ s ∈ Finset.Ico (n + 1) (n + d), (F s : R) * θ ^ (n + d - s) =
          ∑ k ∈ Finset.Ico 1 (max 1 (i + j - n)), (F (i + j - k) : R) * bigOmegaR F θ k := by
        simp only [Finset.mul_sum, bigOmegaR]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun x => ⟨i + j - x.2, i + j - n - x.1⟩)
          (fun y => ⟨i + j - n - y.2, i + j - y.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
          omega
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy ⊢
          omega
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
          have h1 : i + j - (i + j - x.2) = x.2 := by omega
          have h2 : (i + j - x.2) - (i + j - n - x.1) = n + x.1 - x.2 := by omega
          have h3 : i + j - (n + x.1) = i + j - n - x.1 := by omega
          rw [h1, h2, h3]
          ring
      rw [hd0, hrem]
    have hsplit_neg :
        ∑ k ∈ Finset.Ico 1 (i + 1), (F (i + j - k) : R) * bigOmegaR F θ k =
        ∑ k ∈ Finset.Ico 1 (max 1 (i + j - n)), (F (i + j - k) : R) * bigOmegaR F θ k +
        ∑ k ∈ Finset.Ico (max 1 (i + j - n)) (i + 1), (F (i + j - k) : R) * bigOmegaR F θ k :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    rw [hsplit_pos, hge_part, hsplit_neg]
    ring

lemma omegaR_basisMul {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R)
    (hn : 2 ≤ n)
    (hrel : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) = 0)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    omegaR F θ i * omegaR F θ j =
      ∑ k ∈ Finset.range n, (nakagawaBasisMul n F i j k : R) * omegaR F θ k := by
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : omegaR F θ 0 = 1 := by simp [omegaR]
    rw [h0, one_mul, nakagawaBasisMul_zero_left]
    rw [Finset.sum_eq_single j]
    · simp [basisVec]
    · intro k _ hkj; simp [basisVec, hkj]
    · intro hjn; exact absurd (Finset.mem_range.mpr hj) hjn
  · by_cases hj0 : j = 0
    · subst hj0
      have h0 : omegaR F θ 0 = 1 := by simp [omegaR]
      rw [h0, mul_one, nakagawaBasisMul_zero_right]
      rw [Finset.sum_eq_single i]
      · simp [basisVec]
      · intro k _ hki; simp [basisVec, hki]
      · intro hin; exact absurd (Finset.mem_range.mpr hi) hin
    · by_cases hij : i ≤ j
      · exact omegaR_basisMul_le n F θ hn hrel (Nat.pos_of_ne_zero hi0) hij hj
      · have hji : j ≤ i := le_of_not_ge hij
        rw [mul_comm, omegaR_basisMul_le n F θ hn hrel (Nat.pos_of_ne_zero hj0) hji hi]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [nakagawaBasisMul_comm]

lemma part1b_one {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, (nakagawaOne k : R) * omegaR F θ k = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [nakagawaOne, basisVec, omegaR]
  · intro k _ hk0; simp [nakagawaOne, basisVec, hk0]
  · intro h0n; exact absurd (Finset.mem_range.mpr (by omega)) h0n

lemma part1b_add {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R) (u v : Nat → Int) :
    (∑ k ∈ Finset.range n, (vecAdd u v k : R) * omegaR F θ k) =
      (∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k) +
      (∑ k ∈ Finset.range n, (v k : R) * omegaR F θ k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vecAdd]
  push_cast
  ring

lemma part1b_mul {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R)
    (hn : 2 ≤ n)
    (hrel : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) = 0)
    (u v : Nat → Int) :
    (∑ k ∈ Finset.range n, (nakagawaMul n F u v k : R) * omegaR F θ k) =
      (∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k) *
      (∑ k ∈ Finset.range n, (v k : R) * omegaR F θ k) := by
  have hpair : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      ((u i : R) * omegaR F θ i) * ((v j : R) * omegaR F θ j) =
      ∑ k ∈ Finset.range n,
        ((u i : R) * (v j : R) * (nakagawaBasisMul n F i j k : R)) * omegaR F θ k := by
    intro i hi j hj
    have hprod := omegaR_basisMul n F θ hn hrel (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    calc
      ((u i : R) * omegaR F θ i) * ((v j : R) * omegaR F θ j)
          = ((u i : R) * (v j : R)) * (omegaR F θ i * omegaR F θ j) := by ring
      _ = ((u i : R) * (v j : R)) * ∑ k ∈ Finset.range n, (nakagawaBasisMul n F i j k : R) * omegaR F θ k := by
            rw [hprod]
      _ = ∑ k ∈ Finset.range n,
            ((u i : R) * (v j : R) * (nakagawaBasisMul n F i j k : R)) * omegaR F θ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
  calc
    (∑ k ∈ Finset.range n, (nakagawaMul n F u v k : R) * omegaR F θ k)
        = ∑ k ∈ Finset.range n,
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              ((u i : R) * (v j : R) * (nakagawaBasisMul n F i j k : R)) * omegaR F θ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [nakagawaMul, sumNat_int_eq]
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.range n,
            ((u i : R) * (v j : R) * (nakagawaBasisMul n F i j k : R)) * omegaR F θ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((u i : R) * omegaR F θ i) * ((v j : R) * omegaR F θ j) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
            (hpair i hi j hj).symm
    _ = (∑ i ∈ Finset.range n, (u i : R) * omegaR F θ i) *
        (∑ j ∈ Finset.range n, (v j : R) * omegaR F θ j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma part1b_monic_fwd {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R)
    (hn : 2 ≤ n) (u : Nat → Int) :
    ∃ c : Nat → Int, (∑ k ∈ Finset.range n, (c k : R) * θ ^ k) =
      ∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k := by
  let c : Nat → Int := fun m => if m = 0 then u 0 else
    ∑ k ∈ Finset.range n, if m ≤ k then u k * F (k - m) else 0
  refine ⟨c, ?_⟩
  have h0 : ∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k =
      (u 0 : R) * 1 + ∑ k ∈ Finset.Ico 1 n,
        ∑ r ∈ Finset.range k, ((u k : R) * (F r : R)) * θ ^ (k - r) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h0' : (u 0 : R) * omegaR F θ 0 = (u 0 : R) * 1 := by simp [omegaR]
    rw [h0']
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp [omegaR, show k ≠ 0 by omega, Finset.mul_sum, mul_assoc]
  have hswap :
      (∑ k ∈ Finset.Ico 1 n,
        ∑ r ∈ Finset.range k, ((u k : R) * (F r : R)) * θ ^ (k - r)) =
      ∑ m ∈ Finset.Ico 1 n,
        (∑ k ∈ Finset.range n, if m ≤ k then (u k : R) * (F (k - m) : R) else 0) * θ ^ m := by
    rw [Finset.sum_sigma']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    have hfilt :
        (∑ x ∈ (Finset.Ico 1 n).sigma (fun _ => Finset.range n),
          (if x.1 ≤ x.2 then (u x.2 : R) * (F (x.2 - x.1) : R) else 0) * θ ^ x.1) =
        ∑ x ∈ ((Finset.Ico 1 n).sigma (fun _ => Finset.range n)).filter (fun x => x.1 ≤ x.2),
          ((u x.2 : R) * (F (x.2 - x.1) : R)) * θ ^ x.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun x => ⟨x.1 - x.2, x.1⟩)
      (fun y => ⟨y.2, y.2 - y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter] at hx ⊢
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy ⊢
      omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
      have hsub : x.1 - (x.1 - x.2) = x.2 := by omega
      rw [hsub]
  have hlhs : ∑ k ∈ Finset.range n, (c k : R) * θ ^ k =
      (c 0 : R) * θ ^ 0 + ∑ m ∈ Finset.Ico 1 n, (c m : R) * θ ^ m := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hlhs, h0, hswap]
  simp only [c, ↓reduceIte, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  simp only [show m ≠ 0 by omega, ↓reduceIte]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma part1b_monic_bwd {R : Type} [CommRing R] (n : Nat) (F : Nat → Int) (θ : R)
    (hF0 : F 0 = 1) (c : Nat → Int) :
    ∃ u : Nat → Int, (∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k) =
      ∑ k ∈ Finset.range n, (c k : R) * θ ^ k := by
  have hind : ∀ m : Nat, ∀ d : Nat → Int, ∃ u : Nat → Int,
      (∑ k ∈ Finset.range m, (u k : R) * omegaR F θ k) =
      ∑ k ∈ Finset.range m, (d k : R) * θ ^ k := by
    intro m
    induction m with
    | zero => intro d; exact ⟨fun _ => 0, by simp⟩
    | succ m ih =>
      intro d
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨d, by simp [omegaR]⟩
      · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have homega_m : omegaR F θ m =
            θ ^ m + ∑ r ∈ Finset.Ico 1 m, (F r : R) * θ ^ (m - r) := by
          rw [omegaR, if_neg hm0, ← Nat.Ico_zero_eq_range,
            Finset.sum_eq_sum_Ico_succ_bot hm_pos]
          simp [hF0]
        let d' : Nat → Int := fun k => if k = 0 then d 0 else d k - d m * F (m - k)
        obtain ⟨u', hu'⟩ := ih d'
        refine ⟨fun k => if k = m then d m else u' k, ?_⟩
        have hu_split :
            (∑ k ∈ Finset.range (m + 1), ((if k = m then d m else u' k : Int) : R) * omegaR F θ k) =
            (∑ k ∈ Finset.range m, (u' k : R) * omegaR F θ k) + (d m : R) * omegaR F θ m := by
          rw [Finset.sum_range_succ]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≠ m := ne_of_lt (Finset.mem_range.mp hk)
          simp [hkm]
        have hrefl :
            ∑ k ∈ Finset.Ico 1 m, (d m : R) * ((F (m - k) : R) * θ ^ k) =
            (d m : R) * ∑ r ∈ Finset.Ico 1 m, (F r : R) * θ ^ (m - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun k => m - k) (fun r => m - r) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
          · intro k hk; rw [Finset.mem_Ico] at hk; omega
          · intro r hr; rw [Finset.mem_Ico] at hr; omega
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hsub : m - (m - k) = k := by omega
            rw [hsub]
        have hd_split :
            ∑ k ∈ Finset.range m, (d' k : R) * θ ^ k =
            (∑ k ∈ Finset.range m, (d k : R) * θ ^ k) -
              (d m : R) * ∑ r ∈ Finset.Ico 1 m, (F r : R) * θ ^ (m - r) := by
          rw [← hrefl]
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm_pos,
            Finset.sum_eq_sum_Ico_succ_bot hm_pos]
          have hsub_ico :
              ∑ k ∈ Finset.Ico 1 m, (d' k : R) * θ ^ k =
              (∑ k ∈ Finset.Ico 1 m, (d k : R) * θ ^ k) -
                ∑ k ∈ Finset.Ico 1 m, (d m : R) * ((F (m - k) : R) * θ ^ k) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            simp only [d', show k ≠ 0 by omega, ↓reduceIte]
            push_cast
            ring
          rw [hsub_ico]
          simp only [d', ↓reduceIte]
          ring
        rw [hu_split, hu', hd_split, homega_m, Finset.sum_range_succ]
        ring
  exact hind n c

lemma prodNat_scale (n : Nat) (c : Int) (hn : 1 ≤ n) :
    prodNat n (fun k => if k = 0 then 1 else c) = c ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [prodNat]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      simp only [prodNat, hm, ↓reduceIte, ih hm1]
      rw [← pow_succ, Nat.succ_sub_one, Nat.sub_add_cancel hm1]

lemma part2_proof (n : Nat) (F : Nat → Int) (c : Int) (hn : 2 ≤ n) :
    (∀ k, k < n → scaleEmbed c nakagawaOne k = nakagawaOne k) ∧
    (∀ u v k, k < n → scaleEmbed c (vecAdd u v) k = vecAdd (scaleEmbed c u) (scaleEmbed c v) k) ∧
    (∀ u v k, k < n → scaleEmbed c (nakagawaMul n (scaleForm c F) u v) k =
      nakagawaMul n F (scaleEmbed c u) (scaleEmbed c v) k) ∧
    prodNat n (fun k => if k = 0 then 1 else c) = c ^ (n - 1) := by
  refine ⟨?_, ?_, ?_, prodNat_scale n c (by omega)⟩
  · intro k _
    by_cases hk : k = 0 <;> simp [scaleEmbed, nakagawaOne, basisVec, hk]
  · intro u v k _
    by_cases hk : k = 0 <;> simp [scaleEmbed, vecAdd, hk] <;> ring
  · intro u v k _
    by_cases hk : k = 0
    · subst hk
      simp only [scaleEmbed, ↓reduceIte, nakagawaMul, sumNat_int_eq]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [nakagawaBasisMul]
        · simp [nakagawaBasisMul, basisVec, Ne.symm hj]
      · by_cases hj : j = 0
        · subst hj; simp [nakagawaBasisMul, basisVec, hi, Ne.symm hi]
        · simp only [nakagawaBasisMul, hi, hj, ↓reduceIte, scaleForm]
          split_ifs <;> ring
    · simp only [scaleEmbed, hk, ↓reduceIte, nakagawaMul, sumNat_int_eq]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [nakagawaBasisMul, basisVec, hk]
        · simp [nakagawaBasisMul, basisVec, hj]; ring
      · by_cases hj : j = 0
        · subst hj; simp [nakagawaBasisMul, basisVec, hi]; ring
        · simp only [nakagawaBasisMul, hi, hj, ↓reduceIte, hk, scaleForm]
          split_ifs <;> ring

lemma part3_quad (F : Int × Int × Int) (u v w : Int × Int) :
    (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2 else 0
     let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2 else 0
     nakagawaMul 2 (quadToForm F) uf vf 0 = (quadMul F u v).1 ∧
     nakagawaMul 2 (quadToForm F) uf vf 1 = (quadMul F u v).2) ∧
    quadMul F (1, 0) u = u ∧
    quadMul F u v = quadMul F v u ∧
    quadMul F (quadMul F u v) w = quadMul F u (quadMul F v w) ∧
    quadRingDisc F = quadDisc F := by
  rcases F with ⟨a, b, c⟩
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  rcases w with ⟨w0, w1⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [nakagawaMul, sumNat, nakagawaBasisMul, quadToForm, quadMul, basisVec]; ring
  · simp [nakagawaMul, sumNat, nakagawaBasisMul, quadToForm, quadMul, basisVec]; ring
  · simp [quadMul]
  · simp [quadMul]; constructor <;> ring
  · simp [quadMul]; constructor <;> ring
  · simp [quadRingDisc, quadTrace, quadMul, quadDisc]; ring

lemma part3_cubic (F : Int × Int × Int × Int) (u v w : Int × Int × Int) :
    (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2.1 else if k = 2 then u.2.2 else 0
     let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2.1 else if k = 2 then v.2.2 else 0
     nakagawaMul 3 (cubicToForm F) uf vf 0 = (cubicMul F u v).1 ∧
     nakagawaMul 3 (cubicToForm F) uf vf 1 = (cubicMul F u v).2.1 ∧
     nakagawaMul 3 (cubicToForm F) uf vf 2 = (cubicMul F u v).2.2) ∧
    cubicMul F (1, 0, 0) u = u ∧
    cubicMul F u v = cubicMul F v u ∧
    cubicMul F (cubicMul F u v) w = cubicMul F u (cubicMul F v w) ∧
    cubicRingDisc F = cubicDisc F := by
  rcases F with ⟨a, b, c, d⟩
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  rcases w with ⟨w0, w1, w2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [nakagawaMul, sumNat, nakagawaBasisMul, cubicToForm, cubicMul, basisVec]; ring
  · simp [nakagawaMul, sumNat, nakagawaBasisMul, cubicToForm, cubicMul, basisVec]; ring
  · simp [nakagawaMul, sumNat, nakagawaBasisMul, cubicToForm, cubicMul, basisVec]; ring
  · simp [cubicMul]
  · simp [cubicMul]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp [cubicMul]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp [cubicRingDisc, cubicTrace, cubicMul, det3, cubicDisc]; ring

abbrev Mat3 := (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)

def matMul3 (A B : Mat3) : Mat3 :=
  let (a0, a1, a2) := A
  let (b0, b1, b2) := B
  ((a0.1 * b0.1 + a0.2.1 * b1.1 + a0.2.2 * b2.1,
    a0.1 * b0.2.1 + a0.2.1 * b1.2.1 + a0.2.2 * b2.2.1,
    a0.1 * b0.2.2 + a0.2.1 * b1.2.2 + a0.2.2 * b2.2.2),
   (a1.1 * b0.1 + a1.2.1 * b1.1 + a1.2.2 * b2.1,
    a1.1 * b0.2.1 + a1.2.1 * b1.2.1 + a1.2.2 * b2.2.1,
    a1.1 * b0.2.2 + a1.2.1 * b1.2.2 + a1.2.2 * b2.2.2),
   (a2.1 * b0.1 + a2.2.1 * b1.1 + a2.2.2 * b2.1,
    a2.1 * b0.2.1 + a2.2.1 * b1.2.1 + a2.2.2 * b2.2.1,
    a2.1 * b0.2.2 + a2.2.1 * b1.2.2 + a2.2.2 * b2.2.2))

def matTrans3 (A : Mat3) : Mat3 :=
  let (a0, a1, a2) := A
  ((a0.1, a1.1, a2.1), (a0.2.1, a1.2.1, a2.2.1), (a0.2.2, a1.2.2, a2.2.2))

def matTrace3 (A : Mat3) : Int :=
  A.1.1 + A.2.1.2.1 + A.2.2.2.2

def matDet3 (A : Mat3) : Int :=
  det3 A.1 A.2.1 A.2.2

def matAdj3 (A : Mat3) : Mat3 :=
  let ((a00, a01, a02), (a10, a11, a12), (a20, a21, a22)) := A
  ((a11 * a22 - a12 * a21, -(a01 * a22 - a02 * a21), a01 * a12 - a02 * a11),
   (-(a10 * a22 - a12 * a20), a00 * a22 - a02 * a20, -(a00 * a12 - a02 * a10)),
   (a10 * a21 - a11 * a20, -(a00 * a21 - a01 * a20), a00 * a11 - a01 * a10))

lemma matDet3_mul (A B : Mat3) : matDet3 (matMul3 A B) = matDet3 A * matDet3 B := by
  rcases A with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rcases B with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simp [matDet3, det3, matMul3]; ring

lemma matDet3_trans (A : Mat3) : matDet3 (matTrans3 A) = matDet3 A := by
  rcases A with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simp [matDet3, det3, matTrans3]; ring

lemma matTrace3_conj_adj (M A : Mat3) :
    matTrace3 (matMul3 M (matMul3 A (matAdj3 M))) = matDet3 M * matTrace3 A := by
  rcases M with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rcases A with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simp [matTrace3, matMul3, matAdj3, matDet3, det3]; ring

lemma matTrace3_mul_adj (M B : Mat3) :
    matTrace3 (matMul3 (matMul3 B M) (matAdj3 M)) = matDet3 M * matTrace3 B := by
  rcases M with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rcases B with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simp [matTrace3, matMul3, matAdj3, matDet3, det3]; ring

def cubicLeftMat (F : Int × Int × Int × Int) (u : Int × Int × Int) : Mat3 :=
  let c0 := cubicMul F u (1, 0, 0)
  let c1 := cubicMul F u (0, 1, 0)
  let c2 := cubicMul F u (0, 0, 1)
  ((c0.1, c1.1, c2.1), (c0.2.1, c1.2.1, c2.2.1), (c0.2.2, c1.2.2, c2.2.2))

def cubicGramMat (F : Int × Int × Int × Int) : Mat3 :=
  let e0 : Int × Int × Int := (1, 0, 0)
  let e1 : Int × Int × Int := (0, 1, 0)
  let e2 : Int × Int × Int := (0, 0, 1)
  ((cubicTrace F (cubicMul F e0 e0), cubicTrace F (cubicMul F e0 e1), cubicTrace F (cubicMul F e0 e2)),
   (cubicTrace F (cubicMul F e1 e0), cubicTrace F (cubicMul F e1 e1), cubicTrace F (cubicMul F e1 e2)),
   (cubicTrace F (cubicMul F e2 e0), cubicTrace F (cubicMul F e2 e1), cubicTrace F (cubicMul F e2 e2)))

lemma part4_proof :
    (∀ (F G : Int × Int × Int) (t m : Int), m ≠ 0 →
      (let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
       (∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) →
       quadDisc F = m * m * quadDisc G ∧
       (isSquarefreeInt (quadDisc F) → m = 1 ∨ m = -1))) ∧
    (∀ (F G : Int × Int × Int × Int) (t1 b11 b12 t2 b21 b22 : Int),
      (let φ : Int × Int × Int → Int × Int × Int := fun u =>
         (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21,
          u.2.1 * b12 + u.2.2 * b22)
       let m := b11 * b22 - b12 * b21
       m ≠ 0 →
       (∀ u v, φ (cubicMul F u v) = cubicMul G (φ u) (φ v)) →
       cubicDisc F = m * m * cubicDisc G ∧
       (isSquarefreeInt (cubicDisc F) → m = 1 ∨ m = -1))) := by
  constructor
  · intro F G t m hm φ hφ
    have h11 := hφ (0, 1) (0, 1)
    rcases F with ⟨a, b, c⟩
    rcases G with ⟨a', b', c'⟩
    simp only [φ, quadMul] at h11
    have hc1 : -a * c - b * t = t * t - a' * c' * (m * m) := by
      have h := congrArg Prod.fst h11
      dsimp [φ, quadMul] at h
      linear_combination h
    have hc2 : -b * m = t * m + t * m - b' * (m * m) := by
      have h := congrArg Prod.snd h11
      dsimp [φ, quadMul] at h
      linear_combination h
    have hb_eq : b' * m = b + 2 * t := by
      have hmul : m * (b' * m - (b + 2 * t)) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hm
      · linarith
    have hdisc : quadDisc (a, b, c) = m * m * quadDisc (a', b', c') := by
      simp only [quadDisc]
      linear_combination -(b + 2 * t + b' * m) * hb_eq + 4 * hc1
    refine ⟨hdisc, fun hsf => hsf.2 m ⟨quadDisc (a', b', c'), hdisc⟩⟩
  · intro F G t1 b11 b12 t2 b21 b22 φ m hm hφ
    let M : Mat3 := ((1, t1, t2), (0, b11, b21), (0, b12, b22))
    have hdetM : matDet3 M = m := by
      simp [M, matDet3, det3, m]; ring
    have hmat_eq : ∀ u, matMul3 M (cubicLeftMat F u) = matMul3 (cubicLeftMat G (φ u)) M := by
      intro u
      have h0 := hφ u (1, 0, 0)
      have h1 := hφ u (0, 1, 0)
      have h2 := hφ u (0, 0, 1)
      have hp00 : (φ (cubicMul F u (1, 0, 0))).1 = (cubicMul G (φ u) (φ (1, 0, 0))).1 := congrArg Prod.fst h0
      have hp01 : (φ (cubicMul F u (1, 0, 0))).2.1 = (cubicMul G (φ u) (φ (1, 0, 0))).2.1 := congrArg (fun x => x.2.1) h0
      have hp02 : (φ (cubicMul F u (1, 0, 0))).2.2 = (cubicMul G (φ u) (φ (1, 0, 0))).2.2 := congrArg (fun x => x.2.2) h0
      have hp10 : (φ (cubicMul F u (0, 1, 0))).1 = (cubicMul G (φ u) (φ (0, 1, 0))).1 := congrArg Prod.fst h1
      have hp11 : (φ (cubicMul F u (0, 1, 0))).2.1 = (cubicMul G (φ u) (φ (0, 1, 0))).2.1 := congrArg (fun x => x.2.1) h1
      have hp12 : (φ (cubicMul F u (0, 1, 0))).2.2 = (cubicMul G (φ u) (φ (0, 1, 0))).2.2 := congrArg (fun x => x.2.2) h1
      have hp20 : (φ (cubicMul F u (0, 0, 1))).1 = (cubicMul G (φ u) (φ (0, 0, 1))).1 := congrArg Prod.fst h2
      have hp21 : (φ (cubicMul F u (0, 0, 1))).2.1 = (cubicMul G (φ u) (φ (0, 0, 1))).2.1 := congrArg (fun x => x.2.1) h2
      have hp22 : (φ (cubicMul F u (0, 0, 1))).2.2 = (cubicMul G (φ u) (φ (0, 0, 1))).2.2 := congrArg (fun x => x.2.2) h2
      rcases G with ⟨ga, gb, gc, gd⟩
      simp only [φ, cubicMul] at hp00 hp01 hp02 hp10 hp11 hp12 hp20 hp21 hp22
      simp only [matMul3, M, cubicLeftMat, φ, cubicMul]
      ext <;> dsimp
      · linear_combination hp00
      · linear_combination hp10
      · linear_combination hp20
      · linear_combination hp01
      · linear_combination hp11
      · linear_combination hp21
      · linear_combination hp02
      · linear_combination hp12
      · linear_combination hp22
    have htrace : ∀ u, cubicTrace F u = cubicTrace G (φ u) := by
      intro u
      have htr1 : matTrace3 (matMul3 M (matMul3 (cubicLeftMat F u) (matAdj3 M))) =
          matTrace3 (matMul3 (matMul3 (cubicLeftMat G (φ u)) M) (matAdj3 M)) := by
        rw [← hmat_eq u]
        rcases M with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
        rcases cubicLeftMat F u with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
        simp [matTrace3, matMul3, matAdj3]; ring
      rw [matTrace3_conj_adj, matTrace3_mul_adj, hdetM] at htr1
      have htrF : matTrace3 (cubicLeftMat F u) = cubicTrace F u := by
        rcases F with ⟨_, _, _, _⟩; rcases u with ⟨_, _, _⟩
        simp [matTrace3, cubicLeftMat, cubicTrace, cubicMul]
      have htrG : matTrace3 (cubicLeftMat G (φ u)) = cubicTrace G (φ u) := by
        rcases G with ⟨_, _, _, _⟩; rcases φ u with ⟨_, _, _⟩
        simp [matTrace3, cubicLeftMat, cubicTrace, cubicMul]
      rw [htrF, htrG] at htr1
      have hmul : m * (cubicTrace F u - cubicTrace G (φ u)) = 0 := by linear_combination htr1
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hm
      · linarith
    have hgram : cubicGramMat F = matMul3 (matTrans3 M) (matMul3 (cubicGramMat G) M) := by
      let e0 : Int × Int × Int := (1, 0, 0)
      let e1 : Int × Int × Int := (0, 1, 0)
      let e2 : Int × Int × Int := (0, 0, 1)
      have h00 : cubicTrace F (cubicMul F e0 e0) = cubicTrace G (cubicMul G (φ e0) (φ e0)) := by
        rw [htrace, hφ]
      have h01 : cubicTrace F (cubicMul F e0 e1) = cubicTrace G (cubicMul G (φ e0) (φ e1)) := by
        rw [htrace, hφ]
      have h02 : cubicTrace F (cubicMul F e0 e2) = cubicTrace G (cubicMul G (φ e0) (φ e2)) := by
        rw [htrace, hφ]
      have h10 : cubicTrace F (cubicMul F e1 e0) = cubicTrace G (cubicMul G (φ e1) (φ e0)) := by
        rw [htrace, hφ]
      have h11 : cubicTrace F (cubicMul F e1 e1) = cubicTrace G (cubicMul G (φ e1) (φ e1)) := by
        rw [htrace, hφ]
      have h12 : cubicTrace F (cubicMul F e1 e2) = cubicTrace G (cubicMul G (φ e1) (φ e2)) := by
        rw [htrace, hφ]
      have h20 : cubicTrace F (cubicMul F e2 e0) = cubicTrace G (cubicMul G (φ e2) (φ e0)) := by
        rw [htrace, hφ]
      have h21 : cubicTrace F (cubicMul F e2 e1) = cubicTrace G (cubicMul G (φ e2) (φ e1)) := by
        rw [htrace, hφ]
      have h22 : cubicTrace F (cubicMul F e2 e2) = cubicTrace G (cubicMul G (φ e2) (φ e2)) := by
        rw [htrace, hφ]
      rcases G with ⟨ga, gb, gc, gd⟩
      simp only [cubicGramMat]
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      simp only [φ, e0, e1, e2, cubicTrace, cubicMul, matMul3, matTrans3, M]
      ext <;> dsimp <;> ring
    have hringDisc : cubicRingDisc F = m * m * cubicRingDisc G := by
      have hF : cubicRingDisc F = matDet3 (cubicGramMat F) := rfl
      have hG : cubicRingDisc G = matDet3 (cubicGramMat G) := rfl
      rw [hF, hG, hgram, matDet3_mul, matDet3_mul, matDet3_trans, hdetM]
      ring
    have hdisc : cubicDisc F = m * m * cubicDisc G := by
      rw [← (part3_cubic F (0, 0, 0) (0, 0, 0) (0, 0, 0)).2.2.2.2,
          ← (part3_cubic G (0, 0, 0) (0, 0, 0) (0, 0, 0)).2.2.2.2]
      exact hringDisc
    refine ⟨hdisc, fun hsf => hsf.2 m ⟨cubicDisc G, hdisc⟩⟩

lemma div_three_of_sq_div_three (z : Int) (hz : 3 ∣ z * z) : 3 ∣ z := by
  rcases hz with ⟨w, hw⟩
  have hr : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  let q := z / 3
  have hdiv : z = 3 * q + z % 3 := by omega
  rcases hr with h0 | h1 | h2
  · exact ⟨q, by omega⟩
  · exfalso
    have hsq : z * z = 3 * (3 * q * q + 2 * q) + 1 := by
      rw [hdiv, h1]; ring
    omega
  · exfalso
    have hsq : z * z = 3 * (3 * q * q + 4 * q + 1) + 1 := by
      rw [hdiv, h2]; ring
    omega

lemma part5_aux_cubic_hom (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int)
    (u v : Int × Int × Int) :
    cubicActHom F γ (cubicMul (actCubic F γ) u v) =
      cubicMul F (cubicActHom F γ u) (cubicActHom F γ v) := by
  rcases F with ⟨a, b, c, d⟩; rcases γ with ⟨p, q, r, s⟩
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
  simp only [cubicActHom, cubicMul, actCubic]
  ext <;> dsimp <;> ring

lemma part5d_hom (a b c d p q r s g0 g1 g2 g3 m t1 t2 u0 u1 u2 v0 v1 v2 : Int)
    (hdet : p * s - q * r = m)
    (hact : actCubic (a, b, c, d) (p, q, r, s) = (m * g0, m * g1, m * g2, m * g3))
    (hm : m ≠ 0)
    (hT1 : -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s) = m * t1)
    (hT2 : -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s) = m * t2) :
    (fun u : Int × Int × Int =>
      (u.1 + u.2.1 * t1 + u.2.2 * t2, u.2.1 * p + u.2.2 * q, u.2.1 * r + u.2.2 * s))
      (cubicMul (g0, g1, g2, g3) (u0, u1, u2) (v0, v1, v2)) =
    cubicMul (a, b, c, d)
      (u0 + u1 * t1 + u2 * t2, u1 * p + u2 * q, u1 * r + u2 * s)
      (v0 + v1 * t1 + v2 * t2, v1 * p + v2 * q, v1 * r + v2 * s) := by
  have hhom := part5_aux_cubic_hom (a, b, c, d) (p, q, r, s) (m * u0, u1, u2) (m * v0, v1, v2)
  rw [hact] at hhom
  have hhom0 := congrArg Prod.fst hhom
  have hhom1 := congrArg (fun x => x.2.1) hhom
  have hhom2 := congrArg (fun x => x.2.2) hhom
  dsimp [cubicActHom, cubicMul] at hhom0 hhom1 hhom2
  rw [hdet, hT1, hT2] at hhom0 hhom1 hhom2
  have hm2 : m * m ≠ 0 := mul_ne_zero hm hm
  ext <;> dsimp [cubicMul]
  · have heq : m * m * (
        (u0 * v0 - g0 * g3 * (u1 * v2 + u2 * v1) - g1 * g3 * (u2 * v2) +
          (u0 * v1 + u1 * v0 - g1 * (u1 * v1) - g2 * (u1 * v2 + u2 * v1) - g3 * (u2 * v2)) * t1 +
          (u0 * v2 + u2 * v0 + g0 * (u1 * v1) - g2 * (u2 * v2)) * t2) -
        ((u0 + u1 * t1 + u2 * t2) * (v0 + v1 * t1 + v2 * t2) -
          a * d * ((u1 * p + u2 * q) * (v1 * r + v2 * s) + (u1 * r + u2 * s) * (v1 * p + v2 * q)) -
          b * d * ((u1 * r + u2 * s) * (v1 * r + v2 * s)))) = 0 := by
      linear_combination hhom0
    rcases mul_eq_zero.mp heq with h0 | h0
    · exact absurd h0 hm2
    · linarith
  · have heq : m * m * (
        ((u0 * v1 + u1 * v0 - g1 * (u1 * v1) - g2 * (u1 * v2 + u2 * v1) - g3 * (u2 * v2)) * p +
          (u0 * v2 + u2 * v0 + g0 * (u1 * v1) - g2 * (u2 * v2)) * q) -
        ((u0 + u1 * t1 + u2 * t2) * (v1 * p + v2 * q) + (u1 * p + u2 * q) * (v0 + v1 * t1 + v2 * t2) -
          b * ((u1 * p + u2 * q) * (v1 * p + v2 * q)) -
          c * ((u1 * p + u2 * q) * (v1 * r + v2 * s) + (u1 * r + u2 * s) * (v1 * p + v2 * q)) -
          d * ((u1 * r + u2 * s) * (v1 * r + v2 * s)))) = 0 := by
      linear_combination hhom1
    rcases mul_eq_zero.mp heq with h0 | h0
    · exact absurd h0 hm2
    · linarith
  · have heq : m * m * (
        ((u0 * v1 + u1 * v0 - g1 * (u1 * v1) - g2 * (u1 * v2 + u2 * v1) - g3 * (u2 * v2)) * r +
          (u0 * v2 + u2 * v0 + g0 * (u1 * v1) - g2 * (u2 * v2)) * s) -
        ((u0 + u1 * t1 + u2 * t2) * (v1 * r + v2 * s) + (u1 * r + u2 * s) * (v0 + v1 * t1 + v2 * t2) +
          a * ((u1 * p + u2 * q) * (v1 * p + v2 * q)) -
          c * ((u1 * r + u2 * s) * (v1 * r + v2 * s)))) = 0 := by
      linear_combination hhom2
    rcases mul_eq_zero.mp heq with h0 | h0
    · exact absurd h0 hm2
    · linarith

lemma part5_proof :
    (∀ (F : Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      quadDisc (actQuad F γ) = Δ * Δ * quadDisc F ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ (φ ψ : Int × Int → Int × Int),
          φ (1, 0) = (1, 0) ∧
          (∀ u v, φ (quadMul (actQuad F γ) u v) = quadMul F (φ u) (φ v)) ∧
          (∀ u, ψ (φ u) = u) ∧ (∀ u, φ (ψ u) = u))) ∧
    (∀ (F : Int × Int × Int) (m : Int), 0 < m →
      ((∃ (G : Int × Int × Int) (t : Int),
        let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
        ∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) ↔
       (m * m ∣ quadDisc F ∧
        ((quadDisc F / (m * m)) % 4 = 0 ∨ (quadDisc F / (m * m)) % 4 = 1)))) ∧
    (∀ (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      cubicDisc (actCubic F γ) = Δ * Δ * Δ * Δ * Δ * Δ * cubicDisc F ∧
      cubicActHom F γ (1, 0, 0) = (1, 0, 0) ∧
      (∀ u v, cubicActHom F γ (cubicMul (actCubic F γ) u v) =
        cubicMul F (cubicActHom F γ u) (cubicActHom F γ v)) ∧
      det3 (cubicActHom F γ (1, 0, 0)) (cubicActHom F γ (0, 1, 0)) (cubicActHom F γ (0, 0, 1)) =
        Δ * Δ * Δ ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ ψ : Int × Int × Int → Int × Int × Int,
          (∀ u, ψ (cubicActHom F γ u) = u) ∧ (∀ u, cubicActHom F γ (ψ u) = u))) ∧
    (∀ (F G : Int × Int × Int × Int) (γ : Int × Int × Int × Int) (m : Int),
      0 < m → γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = m →
      actCubic F γ = (m * G.1, m * G.2.1, m * G.2.2.1, m * G.2.2.2) →
      cubicDisc G = m * m * cubicDisc F ∧
      ∃ (t1 t2 : Int),
        let ψ : Int × Int × Int → Int × Int × Int := fun u =>
          (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * γ.1 + u.2.2 * γ.2.1,
           u.2.1 * γ.2.2.1 + u.2.2 * γ.2.2.2)
        ψ (1, 0, 0) = (1, 0, 0) ∧
        (∀ u v, ψ (cubicMul G u v) = cubicMul F (ψ u) (ψ v)) ∧
        det3 (ψ (1, 0, 0)) (ψ (0, 1, 0)) (ψ (0, 0, 1)) = m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F γ
    rcases F with ⟨a, b, c⟩
    rcases γ with ⟨p, q, r, s⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · simp [quadDisc, actQuad]; ring
    · intro hΔ
      let Δ := p * s - q * r
      let t := -(a * p * q + b * q * r + c * r * s)
      let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * Δ)
      let ψ : Int × Int → Int × Int := fun v => (v.1 - v.2 * Δ * t, v.2 * Δ)
      have hΔ2 : Δ * Δ = 1 := by dsimp [Δ]; rcases hΔ with h | h <;> rw [h] <;> ring
      refine ⟨φ, ψ, by simp [φ], ?_, ?_, ?_⟩
      · intro u v
        rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩
        simp only [φ, quadMul, actQuad]
        ext <;> dsimp <;> ring
      · intro u
        rcases u with ⟨u0, u1⟩
        simp only [φ, ψ]
        ext <;> dsimp
        · linear_combination -u1 * t * hΔ2
        · linear_combination u1 * hΔ2
      · intro v
        rcases v with ⟨v0, v1⟩
        simp only [φ, ψ]
        ext <;> dsimp
        · ring
        · linear_combination v1 * hΔ2
  · intro F m hm
    constructor
    · rintro ⟨G, t, hφ⟩
      have hdisc := (part4_proof.1 F G t m (ne_of_gt hm) hφ).1
      refine ⟨⟨quadDisc G, hdisc⟩, ?_⟩
      have hm2 : m * m ≠ 0 := mul_ne_zero (ne_of_gt hm) (ne_of_gt hm)
      have hdiv : quadDisc F / (m * m) = quadDisc G := by
        rw [hdisc, mul_comm (m * m) (quadDisc G), Int.mul_ediv_cancel _ hm2]
      rw [hdiv]
      rcases G with ⟨a', b', c'⟩
      simp only [quadDisc]
      have hb' : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
      let q' := b' / 2
      have hbdiv : b' = 2 * q' + b' % 2 := by omega
      rcases hb' with h0 | h1
      · left
        have heq : b' * b' - 4 * a' * c' = 4 * (q' * q' - a' * c') := by
          rw [hbdiv, h0]; ring
        omega
      · right
        have heq : b' * b' - 4 * a' * c' = 4 * (q' * q' + q' - a' * c') + 1 := by
          rw [hbdiv, h1]; ring
        omega
    · rintro ⟨⟨D', hD'⟩, hmod⟩
      have hm2 : m * m ≠ 0 := mul_ne_zero (ne_of_gt hm) (ne_of_gt hm)
      have hdiv : quadDisc F / (m * m) = D' := by
        rw [hD', mul_comm (m * m) D', Int.mul_ediv_cancel _ hm2]
      rw [hdiv] at hmod
      rcases F with ⟨a, b, c⟩
      simp only [quadDisc] at hD'
      let b' : Int := D' % 2
      have h2div : 2 ∣ b' * m - b := by
        have hbm : b * b = m * m * D' + 4 * a * c := by linarith
        have h4 : (b' * m) * (b' * m) % 4 = (b * b) % 4 := by
          have hb'sq : (b' * b') % 4 = D' % 4 := by
            rcases hmod with h0 | h1
            · have hb'0 : b' = 0 := by dsimp [b']; omega
              rw [hb'0, h0]; norm_num
            · have hb'1 : b' = 1 := by dsimp [b']; omega
              rw [hb'1, h1]; norm_num
          have h1 : (b' * m) * (b' * m) % 4 = ((b' * b') * (m * m)) % 4 := by ring_nf
          have h2 : (b * b) % 4 = ((D' * (m * m)) + 4 * (a * c)) % 4 := by
            congr 1; linarith
          rw [h1, h2, Int.add_mul_emod_self_left, Int.mul_emod, hb'sq, ← Int.mul_emod]
        have hbm_parity : (b' * m) % 2 = b % 2 := by
          let q1 := (b' * m) / 2
          let q2 := b / 2
          have hbm_mod : b' * m = 2 * q1 + (b' * m) % 2 := by omega
          have hb_mod : b = 2 * q2 + b % 2 := by omega
          have hr1 : (b' * m) % 2 = 0 ∨ (b' * m) % 2 = 1 := by omega
          have hr2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
          · omega
          · exfalso
            have hs1 : (b' * m) * (b' * m) = 4 * (q1 * q1) := by
              rw [hbm_mod, r1]; ring
            have hs2 : b * b = 4 * (q2 * q2 + q2) + 1 := by
              rw [hb_mod, r2]; ring
            omega
          · exfalso
            have hs1 : (b' * m) * (b' * m) = 4 * (q1 * q1 + q1) + 1 := by
              rw [hbm_mod, r1]; ring
            have hs2 : b * b = 4 * (q2 * q2) := by
              rw [hb_mod, r2]; ring
            omega
          · omega
        exact ⟨(b' * m - b) / 2, by omega⟩
      rcases h2div with ⟨t, ht⟩
      have h4div : 4 ∣ b' * b' - D' := by
        rcases hmod with h0 | h1
        · have hb'0 : b' = 0 := by simp [b']; omega
          rw [hb'0]; exact ⟨-(D' / 4), by omega⟩
        · have hb'1 : b' = 1 := by simp [b']; omega
          rw [hb'1]; exact ⟨-(D' / 4), by omega⟩
      rcases h4div with ⟨c', hc'⟩
      refine ⟨(1, b', c'), t, ?_⟩
      dsimp only
      intro u v
      rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩
      simp only [quadMul]
      ext <;> dsimp
      · have h4eq : 4 * (((u0 * v0 - a * c * (u1 * v1)) + (u0 * v1 + u1 * v0 - b * (u1 * v1)) * t) -
            ((u0 + u1 * t) * (v0 + v1 * t) - 1 * c' * (u1 * m * (v1 * m)))) = 0 := by
          linear_combination -(u1 * v1) * m * m * hc' + (u1 * v1) * hD' +
            (u1 * v1) * (b' * m + b + 2 * t) * ht
        linarith
      · linear_combination (u1 * v1 * m) * ht
  · intro F γ
    rcases F with ⟨a, b, c, d⟩
    rcases γ with ⟨p, q, r, s⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [cubicDisc, actCubic]; ring
    · simp [cubicActHom]
    · intro u v
      rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
      simp only [cubicActHom, cubicMul, actCubic]
      ext <;> dsimp <;> ring
    · simp [cubicActHom, det3]; ring
    · intro hΔ
      let Δ := p * s - q * r
      have hΔ2 : Δ * Δ = 1 := by dsimp [Δ]; rcases hΔ with h | h <;> rw [h] <;> ring
      let t1 := -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)
      let t2 := -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s)
      let ψ : Int × Int × Int → Int × Int × Int := fun v =>
        let u1 := v.2.1 * s - v.2.2 * q
        let u2 := -v.2.1 * r + v.2.2 * p
        (v.1 - u1 * t1 - u2 * t2, u1, u2)
      refine ⟨ψ, ?_, ?_⟩
      · intro u
        rcases u with ⟨u0, u1, u2⟩
        simp only [ψ, cubicActHom]
        change (u0 + u1 * t1 + u2 * t2 - ((u1 * (Δ * p) + u2 * (Δ * q)) * s - (u1 * (Δ * r) + u2 * (Δ * s)) * q) * t1 -
          (-(u1 * (Δ * p) + u2 * (Δ * q)) * r + (u1 * (Δ * r) + u2 * (Δ * s)) * p) * t2,
          (u1 * (Δ * p) + u2 * (Δ * q)) * s - (u1 * (Δ * r) + u2 * (Δ * s)) * q,
          -(u1 * (Δ * p) + u2 * (Δ * q)) * r + (u1 * (Δ * r) + u2 * (Δ * s)) * p) = (u0, u1, u2)
        have hid1 : (u1 * (Δ * p) + u2 * (Δ * q)) * s - (u1 * (Δ * r) + u2 * (Δ * s)) * q = u1 := by
          have : (u1 * (Δ * p) + u2 * (Δ * q)) * s - (u1 * (Δ * r) + u2 * (Δ * s)) * q =
              u1 * (Δ * (p * s - q * r)) := by ring
          rw [this]; change u1 * (Δ * Δ) = u1; rw [hΔ2, mul_one]
        have hid2 : -(u1 * (Δ * p) + u2 * (Δ * q)) * r + (u1 * (Δ * r) + u2 * (Δ * s)) * p = u2 := by
          have : -(u1 * (Δ * p) + u2 * (Δ * q)) * r + (u1 * (Δ * r) + u2 * (Δ * s)) * p =
              u2 * (Δ * (p * s - q * r)) := by ring
          rw [this]; change u2 * (Δ * Δ) = u2; rw [hΔ2, mul_one]
        rw [hid1, hid2]
        ext <;> dsimp <;> ring
      · intro v
        rcases v with ⟨v0, v1, v2⟩
        simp only [ψ, cubicActHom]
        change (v0 - (v1 * s - v2 * q) * t1 - (-v1 * r + v2 * p) * t2 + (v1 * s - v2 * q) * t1 + (-v1 * r + v2 * p) * t2,
          (v1 * s - v2 * q) * (Δ * p) + (-v1 * r + v2 * p) * (Δ * q),
          (v1 * s - v2 * q) * (Δ * r) + (-v1 * r + v2 * p) * (Δ * s)) = (v0, v1, v2)
        have hid1 : (v1 * s - v2 * q) * (Δ * p) + (-v1 * r + v2 * p) * (Δ * q) = v1 := by
          have : (v1 * s - v2 * q) * (Δ * p) + (-v1 * r + v2 * p) * (Δ * q) =
              v1 * (Δ * (p * s - q * r)) := by ring
          rw [this]; change v1 * (Δ * Δ) = v1; rw [hΔ2, mul_one]
        have hid2 : (v1 * s - v2 * q) * (Δ * r) + (-v1 * r + v2 * p) * (Δ * s) = v2 := by
          have : (v1 * s - v2 * q) * (Δ * r) + (-v1 * r + v2 * p) * (Δ * s) =
              v2 * (Δ * (p * s - q * r)) := by ring
          rw [this]; change v2 * (Δ * Δ) = v2; rw [hΔ2, mul_one]
        rw [hid1, hid2]
        ext <;> dsimp <;> ring
  · intro F G γ m hm hdet hact
    rcases F with ⟨a, b, c, d⟩
    rcases G with ⟨g0, g1, g2, g3⟩
    rcases γ with ⟨p, q, r, s⟩
    dsimp only at hdet hact
    have hA : a * p * p * p + b * p * p * r + c * p * r * r + d * r * r * r = m * g0 := by
      have := congrArg Prod.fst hact; simpa [actCubic] using this
    have hB : 3 * a * p * p * q + b * (2 * p * q * r + p * p * s) +
        c * (q * r * r + 2 * p * r * s) + 3 * d * r * r * s = m * g1 := by
      have := congrArg (fun x => x.2.1) hact; simpa [actCubic] using this
    have hC : 3 * a * p * q * q + b * (q * q * r + 2 * p * q * s) +
        c * (2 * q * r * s + p * s * s) + 3 * d * r * s * s = m * g2 := by
      have := congrArg (fun x => x.2.2.1) hact; simpa [actCubic] using this
    have hD : a * q * q * q + b * q * q * s + c * q * s * s + d * s * s * s = m * g3 := by
      have := congrArg (fun x => x.2.2.2) hact; simpa [actCubic] using this
    have hdisc_act : cubicDisc (actCubic (a, b, c, d) (p, q, r, s)) =
        m * m * m * m * m * m * cubicDisc (a, b, c, d) := by
      have h5 := (part5_proof_aux_cubic_disc (a, b, c, d) (p, q, r, s))
      rw [hdet] at h5
      exact h5
    have hdisc_G : cubicDisc (actCubic (a, b, c, d) (p, q, r, s)) =
        m * m * m * m * cubicDisc (g0, g1, g2, g3) := by
      rw [hact]
      simp [cubicDisc]; ring
    have hdisc_eq : cubicDisc (g0, g1, g2, g3) = m * m * cubicDisc (a, b, c, d) := by
      have hm4 : m * m * m * m ≠ 0 := by positivity
      have hmul : m * m * m * m * (cubicDisc (g0, g1, g2, g3) - m * m * cubicDisc (a, b, c, d)) = 0 := by
        linear_combination hdisc_act - hdisc_G
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hm4
      · linarith
    refine ⟨hdisc_eq, ?_⟩
    let T1 : Int := -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)
    let T2 : Int := -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s)
    let k1 : Int := b * p + 2 * c * r - g1
    let k2 : Int := b * q + 2 * c * s - 2 * g2
    have hk1 : 3 * T1 = m * k1 := by
      have hrel1 : 3 * T1 + (3 * a * p * p * q + b * (2 * p * q * r + p * p * s) +
          c * (q * r * r + 2 * p * r * s) + 3 * d * r * r * s) =
          (b * p + 2 * c * r) * (p * s - q * r) := by
        simp only [T1]; ring
      rw [hB, hdet] at hrel1
      simp only [k1]
      linarith
    have hk2 : 3 * T2 = m * k2 := by
      have hrel2 : 3 * T2 + 2 * (3 * a * p * q * q + b * (q * q * r + 2 * p * q * s) +
          c * (2 * q * r * s + p * s * s) + 3 * d * r * s * s) =
          (b * q + 2 * c * s) * (p * s - q * r) := by
        simp only [T2]; ring
      rw [hC, hdet] at hrel2
      simp only [k2]
      linarith
    have hhom_e1 : cubicActHom (a, b, c, d) (p, q, r, s)
        (cubicMul (actCubic (a, b, c, d) (p, q, r, s)) (0, 1, 0) (0, 1, 0)) =
        cubicMul (a, b, c, d) (cubicActHom (a, b, c, d) (p, q, r, s) (0, 1, 0))
          (cubicActHom (a, b, c, d) (p, q, r, s) (0, 1, 0)) := by
      exact part5_aux_cubic_hom (a, b, c, d) (p, q, r, s) (0, 1, 0) (0, 1, 0)
    have he1_fst := congrArg Prod.fst hhom_e1
    rw [hact] at he1_fst
    dsimp [cubicActHom, cubicMul] at he1_fst
    rw [hdet] at he1_fst
    have hsq1 : T1 * T1 + m * g1 * T1 - m * g0 * T2 = m * m * (2 * a * d * p * r + b * d * r * r) := by
      simp only [T1, T2] at he1_fst ⊢
      linear_combination -he1_fst
    have hk1_sq : k1 * k1 + 3 * g1 * k1 - 3 * g0 * k2 = 9 * (2 * a * d * p * r + b * d * r * r) := by
      have hm2 : m * m ≠ 0 := by positivity
      have hmul : m * m * (k1 * k1 + 3 * g1 * k1 - 3 * g0 * k2 - 9 * (2 * a * d * p * r + b * d * r * r)) = 0 := by
        linear_combination 9 * hsq1 - (m * k1 + 3 * T1 + 3 * m * g1) * hk1 + 3 * m * g0 * hk2
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hm2
      · linarith
    have hk1_div : 3 ∣ k1 := by
      apply div_three_of_sq_div_three
      exact ⟨3 * (2 * a * d * p * r + b * d * r * r) - g1 * k1 + g0 * k2, by linarith⟩
    have hhom_e2 : cubicActHom (a, b, c, d) (p, q, r, s)
        (cubicMul (actCubic (a, b, c, d) (p, q, r, s)) (0, 0, 1) (0, 0, 1)) =
        cubicMul (a, b, c, d) (cubicActHom (a, b, c, d) (p, q, r, s) (0, 0, 1))
          (cubicActHom (a, b, c, d) (p, q, r, s) (0, 0, 1)) := by
      exact part5_aux_cubic_hom (a, b, c, d) (p, q, r, s) (0, 0, 1) (0, 0, 1)
    have he2_fst := congrArg Prod.fst hhom_e2
    rw [hact] at he2_fst
    dsimp [cubicActHom, cubicMul] at he2_fst
    rw [hdet] at he2_fst
    have hsq2 : T2 * T2 + m * g2 * T2 + m * g3 * T1 + m * m * g1 * g3 =
        m * m * (2 * a * d * q * s + b * d * s * s) := by
      simp only [T1, T2] at he2_fst ⊢
      linear_combination -he2_fst
    have hk2_sq : k2 * k2 + 3 * g2 * k2 + 3 * g3 * k1 + 9 * g1 * g3 =
        9 * (2 * a * d * q * s + b * d * s * s) := by
      have hm2 : m * m ≠ 0 := by positivity
      have hmul : m * m * (k2 * k2 + 3 * g2 * k2 + 3 * g3 * k1 + 9 * g1 * g3 -
          9 * (2 * a * d * q * s + b * d * s * s)) = 0 := by
        linear_combination 9 * hsq2 - (m * k2 + 3 * T2 + 3 * m * g2) * hk2 - 3 * m * g3 * hk1
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hm2
      · linarith
    have hk2_div : 3 ∣ k2 := by
      apply div_three_of_sq_div_three
      exact ⟨3 * (2 * a * d * q * s + b * d * s * s) - g2 * k2 - g3 * k1 - 3 * g1 * g3, by linarith⟩
    rcases hk1_div with ⟨t1, ht1⟩
    rcases hk2_div with ⟨t2, ht2⟩
    have hT1 : m * t1 = T1 := by rw [ht1] at hk1; linarith
    have hT2 : m * t2 = T2 := by rw [ht2] at hk2; linarith
    refine ⟨t1, t2, by simp, ?_, ?_⟩
    · dsimp only
      intro u v
      rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
      exact part5d_hom a b c d p q r s g0 g1 g2 g3 m t1 t2 u0 u1 u2 v0 v1 v2
        hdet hact (ne_of_gt hm) hT1.symm hT2.symm
    · simp only [det3]
      linear_combination hdet

where
  part5_proof_aux_cubic_disc (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int) :
      cubicDisc (actCubic F γ) =
        (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) * (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) *
        (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) * (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) *
        (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) * (γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1) * cubicDisc F := by
    rcases F with ⟨a, b, c, d⟩; rcases γ with ⟨p, q, r, s⟩
    simp [cubicDisc, actCubic]; ring

lemma part6_proof (F : Int × Int × Int × Int) (x0 x1 x2 : Int) :
    cubicPowerBasisDet F (x0, x1, x2) = evalCubicForm F x1 x2 ∧
    ((∃ k : Int, cubicPowerBasisDet F (x0, x1, x2) * k = 1) ↔
      (evalCubicForm F x1 x2 = 1 ∨ evalCubicForm F x1 x2 = -1)) := by
  have hdet : cubicPowerBasisDet F (x0, x1, x2) = evalCubicForm F x1 x2 := by
    rcases F with ⟨a, b, c, d⟩
    simp [cubicPowerBasisDet, cubicMul, det3, evalCubicForm]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  constructor
  · rintro ⟨k, hk⟩
    by_cases h0 : evalCubicForm F x1 x2 = 0
    · simp [h0] at hk
    · by_cases hpos : 0 < evalCubicForm F x1 x2
      · by_cases h1 : evalCubicForm F x1 x2 = 1
        · exact Or.inl h1
        · exfalso
          have h2 : 2 ≤ evalCubicForm F x1 x2 := by omega
          by_cases hk0 : 0 < k
          · nlinarith
          · nlinarith
      · by_cases hm1 : evalCubicForm F x1 x2 = -1
        · exact Or.inr hm1
        · exfalso
          have hm2 : evalCubicForm F x1 x2 ≤ -2 := by omega
          by_cases hk0 : k < 0
          · nlinarith
          · nlinarith
  · rintro (h | h)
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩

lemma part1b_proof :
    ∀ (R : Type) (rzero rone : R) (radd : R → R → R) (rneg : R → R) (rmul : R → R → R),
      (∀ x y z, radd (radd x y) z = radd x (radd y z)) →
      (∀ x y, radd x y = radd y x) →
      (∀ x, radd rzero x = x) →
      (∀ x, radd x (rneg x) = rzero) →
      (∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)) →
      (∀ x y, rmul x y = rmul y x) →
      (∀ x, rmul rone x = x) →
      (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z)) →
      ∀ (n : Nat) (F : Nat → Int) (θ : R), 2 ≤ n →
        sumNat rzero radd (n + 1) (fun r => zsmulGrp rzero radd rneg (F r) (powMon rone rmul θ (n - r))) = rzero →
        (nakagawaEval rzero rone radd rneg rmul n F θ nakagawaOne = rone) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (vecAdd u v) =
          radd (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (nakagawaMul n F u v) =
          rmul (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (F 0 = 1 →
          (∀ u, ∃ c, polyEval rzero rone radd rneg rmul n θ c =
            nakagawaEval rzero rone radd rneg rmul n F θ u) ∧
          (∀ c, ∃ u, nakagawaEval rzero rone radd rneg rmul n F θ u =
            polyEval rzero rone radd rneg rmul n θ c)) := by
  intro R rzero rone radd rneg rmul hadd_assoc hadd_comm hzero_add hadd_neg
    hmul_assoc hmul_comm hone_mul hleft_distrib n F θ hn hrel
  have hneg_add : ∀ a : R, radd (rneg a) a = rzero := fun a => by
    rw [hadd_comm, hadd_neg]
  let instCR : CommRing R := @CommRing.ofMinimalAxioms R ⟨radd⟩ ⟨rmul⟩ ⟨rneg⟩ ⟨rzero⟩ ⟨rone⟩
    hadd_assoc hzero_add hneg_add hmul_assoc hmul_comm hone_mul hleft_distrib
  letI : CommRing R := instCR
  have hrel' : ∑ r ∈ Finset.range (n + 1), (F r : R) * θ ^ (n - r) = 0 := by
    change sumNat (0 : R) (· + ·) (n + 1) (fun r =>
      zsmulGrp (0 : R) (· + ·) (- ·) (F r) (powMon (1 : R) (· * ·) θ (n - r))) = (0 : R) at hrel
    rw [sumNat_ring_eq] at hrel
    rw [← hrel]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [zsmulGrp_ring_eq, powMon_ring_eq]
  have heval : ∀ u, nakagawaEval rzero rone radd rneg rmul n F θ u =
      ∑ k ∈ Finset.range n, (u k : R) * omegaR F θ k := by
    intro u
    change sumNat (0 : R) (· + ·) n (fun k =>
      zsmulGrp (0 : R) (· + ·) (- ·) (u k)
        (nakagawaOmega (0 : R) (1 : R) (· + ·) (- ·) (· * ·) F θ k)) = _
    rw [sumNat_ring_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmulGrp_ring_eq, nakagawaOmega_eq_omegaR]
  have hpoly : ∀ c, polyEval rzero rone radd rneg rmul n θ c =
      ∑ k ∈ Finset.range n, (c k : R) * θ ^ k := by
    intro c
    change sumNat (0 : R) (· + ·) n (fun k =>
      zsmulGrp (0 : R) (· + ·) (- ·) (c k) (powMon (1 : R) (· * ·) θ k)) = _
    rw [sumNat_ring_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmulGrp_ring_eq, powMon_ring_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval]; exact part1b_one n F θ hn
  · intro u v; simp only [heval]; exact part1b_add n F θ u v
  · intro u v; simp only [heval]; exact part1b_mul n F θ hn hrel' u v
  · intro hF0
    exact ⟨fun u => by simp only [hpoly, heval]; exact part1b_monic_fwd n F θ hn u,
           fun c => by simp only [hpoly, heval]; exact part1b_monic_bwd n F θ hF0 c⟩

end OMA.P_mo_423530

theorem OMA.solution : type_of% @OMA.S_mo_423530.main :=
  ⟨OMA.P_mo_423530.part1_proof, OMA.P_mo_423530.part1b_proof, OMA.P_mo_423530.part2_proof,
    ⟨OMA.P_mo_423530.part3_quad, OMA.P_mo_423530.part3_cubic⟩,
    OMA.P_mo_423530.part4_proof, OMA.P_mo_423530.part5_proof, OMA.P_mo_423530.part6_proof⟩
