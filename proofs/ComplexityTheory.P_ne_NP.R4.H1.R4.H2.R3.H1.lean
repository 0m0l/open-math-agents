import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H1
-- Credit: @para1lel

namespace OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof

open Finset

private lemma two_mul_d_add_sq_le (n : ℕ) :
    let d := n.sqrt / 2
    2 * d + 2 * d * d ≤ n := by
  intro d
  have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have h2d : 2 * d ≤ n.sqrt := by omega
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · have h1 : 2 * d + 2 * d * d ≤ (2 * d) * (2 * d) := by nlinarith
    have h2 : (2 * d) * (2 * d) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h2d h2d
    exact le_trans h1 (le_trans h2 hsq)

private lemma idx_lt_n (n : ℕ) (i : Fin (2 * (n.sqrt / 2))) {j : ℕ} (hj : j < n.sqrt / 2) :
    2 * (n.sqrt / 2) + i.val * (n.sqrt / 2) + j < n := by
  let d := n.sqrt / 2
  have hbound : 2 * d + 2 * d * d ≤ n := two_mul_d_add_sq_le n
  have hi : i.val + 1 ≤ 2 * d := i.isLt
  have hmul : (i.val + 1) * d ≤ 2 * d * d := Nat.mul_le_mul_right d hi
  have hstep : i.val * d + j < (i.val + 1) * d := by
    rw [Nat.add_mul, one_mul]
    omega
  change 2 * d + i.val * d + j < n
  omega

private lemma binSum_lt (d : ℕ) (f : ℕ → Bool) :
    ∑ j ∈ range d, (f j).toNat * 2 ^ j < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    have hbit : (f d).toNat ≤ 1 := by cases f d <;> decide
    have hmul : (f d).toNat * 2 ^ d ≤ 2 ^ d := by
      simpa using Nat.mul_le_mul_right (2 ^ d) hbit
    omega

private lemma binSum_inj (d : ℕ) (f g : ℕ → Bool)
    (h : ∑ j ∈ range d, (f j).toNat * 2 ^ j = ∑ j ∈ range d, (g j).toNat * 2 ^ j) :
    ∀ j < d, f j = g j := by
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    rw [sum_range_succ, sum_range_succ] at h
    have hf := binSum_lt d f
    have hg := binSum_lt d g
    have hfd : f d = g d := by
      cases h1 : f d <;> cases h2 : g d <;>
        simp only [h1, h2, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero] at h ⊢
      · exfalso; omega
      · exfalso; omega
    have hpre : ∑ j ∈ range d, (f j).toNat * 2 ^ j = ∑ j ∈ range d, (g j).toNat * 2 ^ j := by
      rw [hfd] at h
      omega
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · exact ih hpre j hlt
    · exact hfd

private lemma drop_ofFn_getD {n : ℕ} (f : Fin n → Bool) (k idx : ℕ) (h : k + idx < n) :
    ((List.ofFn f).drop k)[idx]?.getD false = f ⟨k + idx, h⟩ := by
  have hlen : k + idx < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact h
  rw [List.getElem?_drop, List.getElem?_eq_getElem hlen, List.getElem_ofFn]
  rfl

private def sgnInt : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private lemma sq_le_two_pow : ∀ q : ℕ, 4 ≤ q → q ^ 2 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ' (a := 2)]
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have h2 : 2 * m ^ 2 ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
    exact le_trans h1 h2

private lemma two_mul_63_pow_45_le : 2 * 63 ^ 45 ≤ 64 ^ 45 := by decide

private lemma pow_63_mul_two_pow_le_pow_64 (d : ℕ) :
    63 ^ d * 2 ^ (d / 45) ≤ 64 ^ d := by
  let r := d / 45
  let rem := d % 45
  have hd : d = 45 * r + rem := by omega
  have h1 : 63 ^ (45 * r) * 2 ^ r ≤ 64 ^ (45 * r) := by
    calc 63 ^ (45 * r) * 2 ^ r
        = (63 ^ 45) ^ r * 2 ^ r := by rw [pow_mul]
      _ = (2 * 63 ^ 45) ^ r := by rw [← mul_pow, Nat.mul_comm]
      _ ≤ (64 ^ 45) ^ r := Nat.pow_le_pow_left two_mul_63_pow_45_le r
      _ = 64 ^ (45 * r) := by rw [← pow_mul]
  have h2 : 63 ^ rem ≤ 64 ^ rem := Nat.pow_le_pow_left (by decide) rem
  calc 63 ^ d * 2 ^ r
      = 63 ^ (45 * r + rem) * 2 ^ r := by rw [hd]
    _ = (63 ^ (45 * r) * 2 ^ r) * 63 ^ rem := by rw [pow_add]; ring
    _ ≤ 64 ^ (45 * r) * 64 ^ rem := Nat.mul_le_mul h1 h2
    _ = 64 ^ (45 * r + rem) := by rw [← pow_add]
    _ = 64 ^ d := by rw [← hd]

private lemma nat_poly_lt_64_ratio (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      63 ^ (n.sqrt / 2) * n ^ (6 * k) < 64 ^ (n.sqrt / 2) := by
  let p : ℕ := 6 * k
  let M : ℕ := 2 * p + 2
  let Q : ℕ := max 4 ((32400) ^ p * (2 * M) ^ (2 * p) + 1)
  let R : ℕ := M * Q
  refine ⟨(90 * R) ^ 2, fun n hn => ?_⟩
  have hQ4 : 4 ≤ Q := le_max_left _ _
  have hQbig : 32400 ^ p * (2 * M) ^ (2 * p) < Q := by
    have := le_max_right 4 (32400 ^ p * (2 * M) ^ (2 * p) + 1)
    omega
  have hM2 : 2 ≤ M := by omega
  have hRpos : 1 ≤ R := by
    have : 2 * 4 ≤ M * Q := Nat.mul_le_mul hM2 hQ4
    omega
  have hn_pos : 0 < n := by
    have : 1 ≤ (90 * R) ^ 2 := by nlinarith
    omega
  refine ⟨hn_pos, ?_⟩
  have hsqrt_ge : 90 * R ≤ n.sqrt := by
    rw [Nat.le_sqrt]
    simpa [pow_two] using hn
  let d := n.sqrt / 2
  let r := d / 45
  have hr_ge_R : R ≤ r := by omega
  have hr_pos : 1 ≤ r := le_trans hRpos hr_ge_R
  have hsqrt_lt : n.sqrt + 1 ≤ 180 * r := by omega
  have hn_lt : n < 32400 * r ^ 2 := by
    have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    have h2 : (n.sqrt + 1) * (n.sqrt + 1) ≤ (180 * r) * (180 * r) :=
      Nat.mul_le_mul hsqrt_lt hsqrt_lt
    have h3 : (180 * r) * (180 * r) = 32400 * r ^ 2 := by ring
    omega
  have hpow_n : n ^ p ≤ 32400 ^ p * r ^ (2 * p) := by
    calc n ^ p
        ≤ (32400 * r ^ 2) ^ p := Nat.pow_le_pow_left (le_of_lt hn_lt) p
      _ = 32400 ^ p * r ^ (2 * p) := by rw [mul_pow, ← pow_mul]
  let q := r / M
  have hq_ge_Q : Q ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
    simpa [R, Nat.mul_comm] using hr_ge_R
  have hq4 : 4 ≤ q := le_trans hQ4 hq_ge_Q
  have hr_le : r ≤ 2 * M * q := by
    have h1 : r < M * (q + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := r) (b := M) (by omega)
      have heq : r / M * M + M = M * (q + 1) := by dsimp only [q]; ring
      omega
    have h2 : q + 1 ≤ 2 * q := by omega
    have h3 : M * (q + 1) ≤ M * (2 * q) := Nat.mul_le_mul_left M h2
    have h4 : M * (2 * q) = 2 * M * q := by ring
    omega
  have h_mid : 32400 ^ p * r ^ (2 * p) < q * q ^ (2 * p) := by
    have h1 : r ^ (2 * p) ≤ (2 * M * q) ^ (2 * p) := Nat.pow_le_pow_left hr_le (2 * p)
    have h2 : 32400 ^ p * r ^ (2 * p) ≤ (32400 ^ p * (2 * M) ^ (2 * p)) * q ^ (2 * p) := by
      calc 32400 ^ p * r ^ (2 * p)
          ≤ 32400 ^ p * (2 * M * q) ^ (2 * p) := Nat.mul_le_mul_left _ h1
        _ = (32400 ^ p * (2 * M) ^ (2 * p)) * q ^ (2 * p) := by rw [mul_pow]; ring
    have hq_lt : 32400 ^ p * (2 * M) ^ (2 * p) < q := lt_of_lt_of_le hQbig hq_ge_Q
    have hqpow_pos : 0 < q ^ (2 * p) := Nat.pow_pos (by omega)
    exact lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_right hq_lt hqpow_pos)
  have h_qpow : q * q ^ (2 * p) ≤ q ^ (2 * M) := by
    have h1 : q * q ^ (2 * p) = q ^ (2 * p + 1) := by ring
    rw [h1]
    exact Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : 2 * p + 1 ≤ 2 * M)
  have h_exp : q ^ (2 * M) ≤ 2 ^ r := by
    have h1 : q ^ (2 * M) = (q ^ 2) ^ M := by rw [← pow_mul]
    have h2 : (q ^ 2) ^ M ≤ (2 ^ q) ^ M := Nat.pow_le_pow_left (sq_le_two_pow q hq4) M
    have h3 : (2 ^ q) ^ M = 2 ^ (q * M) := by rw [← pow_mul]
    have h4 : q * M ≤ r := Nat.div_mul_le_self r M
    have h5 : 2 ^ (q * M) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h4
    omega
  have hnp_lt : n ^ p < 2 ^ r :=
    lt_of_le_of_lt hpow_n (lt_of_lt_of_le h_mid (le_trans h_qpow h_exp))
  have h63_pos : 0 < 63 ^ d := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hnp_lt h63_pos)
    (pow_63_mul_two_pow_le_pow_64 d)

private def optWt : Option Bool → ℕ
  | none => 20
  | some _ => 1

private lemma sum_optWt : ∑ o : Option Bool, optWt o = 22 := by decide

private lemma pow_22_12_le : 22 ^ 12 ≤ 63 * 20 ^ 11 := by decide

private lemma sparse_sign_card_pow_six_le (d : ℕ) :
    let SigSet := (univ : Finset (Fin (2 * d) → Option Bool)).filter fun σ =>
      (∃ i, σ i ≠ none) ∧ 6 * (univ.filter fun i => σ i ≠ none).card ≤ d
    SigSet.card ^ 6 ≤ 63 ^ d := by
  intro SigSet
  have hprod_eq : ∀ σ : Fin (2 * d) → Option Bool,
      ∏ i : Fin (2 * d), optWt (σ i) =
        20 ^ (2 * d - (univ.filter fun i => σ i ≠ none).card) := by
    intro σ
    have hpart :
        ∏ i : Fin (2 * d), optWt (σ i) =
          (∏ i ∈ univ.filter (fun i => σ i = none), optWt (σ i)) *
          (∏ i ∈ univ.filter (fun i => σ i ≠ none), optWt (σ i)) := by
      have := (Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin (2 * d)))
        (fun i => σ i = none) (fun i => optWt (σ i))).symm
      simpa only [ne_eq] using this
    rw [hpart]
    have h1 : ∏ i ∈ univ.filter (fun i => σ i = none), optWt (σ i) =
        20 ^ (univ.filter (fun i => σ i = none)).card := by
      calc ∏ i ∈ univ.filter (fun i => σ i = none), optWt (σ i)
          = ∏ _i ∈ univ.filter (fun i => σ i = none), (20 : ℕ) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]; rfl
        _ = 20 ^ (univ.filter (fun i => σ i = none)).card := Finset.prod_const _
    have h2 : ∏ i ∈ univ.filter (fun i => σ i ≠ none), optWt (σ i) = 1 := by
      calc ∏ i ∈ univ.filter (fun i => σ i ≠ none), optWt (σ i)
          = ∏ _i ∈ univ.filter (fun i => σ i ≠ none), (1 : ℕ) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne := (Finset.mem_filter.mp hi).2
              cases h : σ i with
              | none => exact absurd h hne
              | some _ => rfl
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, mul_one]
    have hcard_sum :
        (univ.filter (fun i : Fin (2 * d) => σ i = none)).card +
        (univ.filter (fun i : Fin (2 * d) => σ i ≠ none)).card = 2 * d := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have hunion : (univ.filter (fun i : Fin (2 * d) => σ i = none)) ∪
          (univ.filter (fun i : Fin (2 * d) => σ i ≠ none)) = univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        exact ⟨fun _ => trivial, fun _ => em (σ i = none)⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hsum_all : ∑ σ : Fin (2 * d) → Option Bool, ∏ i : Fin (2 * d), optWt (σ i) = 22 ^ (2 * d) := by
    calc ∑ σ : Fin (2 * d) → Option Bool, ∏ i : Fin (2 * d), optWt (σ i)
        = ∏ _i : Fin (2 * d), ∑ o : Option Bool, optWt o := (Fintype.prod_sum _).symm
      _ = ∏ _i : Fin (2 * d), 22 := by simp_rw [sum_optWt]
      _ = 22 ^ (2 * d) := by simp
  have hlo : SigSet.card * 20 ^ (2 * d - d / 6) ≤
      ∑ σ ∈ SigSet, ∏ i : Fin (2 * d), optWt (σ i) := by
    calc SigSet.card * 20 ^ (2 * d - d / 6)
        = ∑ _σ ∈ SigSet, 20 ^ (2 * d - d / 6) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ SigSet, ∏ i : Fin (2 * d), optWt (σ i) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          rw [hprod_eq σ]
          have hsupp : 6 * (univ.filter fun i => σ i ≠ none).card ≤ d :=
            ((Finset.mem_filter.mp hσ).2).2
          have hexp : 2 * d - d / 6 ≤ 2 * d - (univ.filter fun i => σ i ≠ none).card := by omega
          exact Nat.pow_le_pow_right (by decide) hexp
  have hhi : ∑ σ ∈ SigSet, ∏ i : Fin (2 * d), optWt (σ i) ≤ 22 ^ (2 * d) := by
    rw [← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hstep : SigSet.card * 20 ^ (2 * d - d / 6) ≤ 22 ^ (2 * d) := le_trans hlo hhi
  have hpow6 : (SigSet.card * 20 ^ (2 * d - d / 6)) ^ 6 ≤ (22 ^ (2 * d)) ^ 6 :=
    Nat.pow_le_pow_left hstep 6
  have hexp6 : 11 * d ≤ (2 * d - d / 6) * 6 := by omega
  have h20 : 20 ^ (11 * d) ≤ (20 ^ (2 * d - d / 6)) ^ 6 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hexp6
  have h63 : (22 ^ (2 * d)) ^ 6 ≤ 63 ^ d * 20 ^ (11 * d) := by
    calc (22 ^ (2 * d)) ^ 6
        = (22 ^ 12) ^ d := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (63 * 20 ^ 11) ^ d := Nat.pow_le_pow_left pow_22_12_le d
      _ = 63 ^ d * 20 ^ (11 * d) := by rw [mul_pow, ← pow_mul]
  have hfinal : SigSet.card ^ 6 * 20 ^ (11 * d) ≤ 63 ^ d * 20 ^ (11 * d) := by
    calc SigSet.card ^ 6 * 20 ^ (11 * d)
        ≤ SigSet.card ^ 6 * (20 ^ (2 * d - d / 6)) ^ 6 := Nat.mul_le_mul_left _ h20
      _ = (SigSet.card * 20 ^ (2 * d - d / 6)) ^ 6 := by rw [mul_pow]
      _ ≤ (22 ^ (2 * d)) ^ 6 := hpow6
      _ ≤ 63 ^ d * 20 ^ (11 * d) := h63
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide))

private lemma unique_block_of_hit {n m : ℕ}
    (out : (Fin n → Bool) × (Fin m → Bool) → List Bool)
    (i : Fin (2 * (n.sqrt / 2)))
    (z₁ z₂ : (Fin n → Bool) × (Fin m → Bool))
    (hsnd : z₁.2 = z₂.2)
    (hout : ∀ j : Fin n,
      ¬(2 * (n.sqrt / 2) + i.val * (n.sqrt / 2) ≤ j.val ∧
        j.val < 2 * (n.sqrt / 2) + i.val * (n.sqrt / 2) + (n.sqrt / 2)) →
      z₁.1 j = z₂.1 j)
    (hscore₁ :
      (∑ r ∈ range (2 * (n.sqrt / 2)),
        (((out z₁).take (2 * (n.sqrt / 2)))[r]?.getD false).toNat *
          ∑ j ∈ range (n.sqrt / 2),
            (((List.ofFn z₁.1).drop (2 * (n.sqrt / 2)))[r * (n.sqrt / 2) + j]?.getD false).toNat * 2 ^ j) %
        2 ^ (n.sqrt / 2) =
      (∑ r ∈ range (2 * (n.sqrt / 2)),
        ((((out z₁).drop n).take (2 * (n.sqrt / 2)))[r]?.getD false).toNat *
          ∑ j ∈ range (n.sqrt / 2),
            (((List.ofFn z₁.1).drop (2 * (n.sqrt / 2)))[r * (n.sqrt / 2) + j]?.getD false).toNat * 2 ^ j) %
        2 ^ (n.sqrt / 2))
    (hscore₂ :
      (∑ r ∈ range (2 * (n.sqrt / 2)),
        (((out z₂).take (2 * (n.sqrt / 2)))[r]?.getD false).toNat *
          ∑ j ∈ range (n.sqrt / 2),
            (((List.ofFn z₂.1).drop (2 * (n.sqrt / 2)))[r * (n.sqrt / 2) + j]?.getD false).toNat * 2 ^ j) %
        2 ^ (n.sqrt / 2) =
      (∑ r ∈ range (2 * (n.sqrt / 2)),
        ((((out z₂).drop n).take (2 * (n.sqrt / 2)))[r]?.getD false).toNat *
          ∑ j ∈ range (n.sqrt / 2),
            (((List.ofFn z₂.1).drop (2 * (n.sqrt / 2)))[r * (n.sqrt / 2) + j]?.getD false).toNat * 2 ^ j) %
        2 ^ (n.sqrt / 2))
    (hsign : ∀ r : Fin (2 * (n.sqrt / 2)),
      (if ((out z₁).take (2 * (n.sqrt / 2)))[r.val]?.getD false =
          (((out z₁).drop n).take (2 * (n.sqrt / 2)))[r.val]?.getD false
        then none else some (((out z₁).take (2 * (n.sqrt / 2)))[r.val]?.getD false)) =
      (if ((out z₂).take (2 * (n.sqrt / 2)))[r.val]?.getD false =
          (((out z₂).drop n).take (2 * (n.sqrt / 2)))[r.val]?.getD false
        then none else some (((out z₂).take (2 * (n.sqrt / 2)))[r.val]?.getD false)))
    (hne : (if ((out z₁).take (2 * (n.sqrt / 2)))[i.val]?.getD false =
        (((out z₁).drop n).take (2 * (n.sqrt / 2)))[i.val]?.getD false
      then none else some (((out z₁).take (2 * (n.sqrt / 2)))[i.val]?.getD false)) ≠ none) :
    z₁ = z₂ := by
  let d := n.sqrt / 2
  let blk := fun (z : (Fin n → Bool) × (Fin m → Bool)) (r : ℕ) =>
    ∑ j ∈ range d, (((List.ofFn z.1).drop (2 * d))[r * d + j]?.getD false).toNat * 2 ^ j
  let sgn := fun (z : (Fin n → Bool) × (Fin m → Bool)) (r : Fin (2 * d)) =>
    if ((out z).take (2 * d))[r.val]?.getD false =
        (((out z).drop n).take (2 * d))[r.val]?.getD false
      then none else some (((out z).take (2 * d))[r.val]?.getD false)
  have hsum_dvd : ∀ z : (Fin n → Bool) × (Fin m → Bool),
      (∑ r ∈ range (2 * d), (((out z).take (2 * d))[r]?.getD false).toNat * blk z r) % 2 ^ d =
      (∑ r ∈ range (2 * d), ((((out z).drop n).take (2 * d))[r]?.getD false).toNat * blk z r) % 2 ^ d →
      ((2 : ℤ) ^ d) ∣ ∑ r : Fin (2 * d), sgnInt (sgn z r) * (blk z r.val : ℤ) := by
    intro z hmod
    let A := ∑ r ∈ range (2 * d), (((out z).take (2 * d))[r]?.getD false).toNat * blk z r
    let B := ∑ r ∈ range (2 * d), ((((out z).drop n).take (2 * d))[r]?.getD false).toNat * blk z r
    have hdvd : ((2 : ℤ) ^ d) ∣ (A : ℤ) - (B : ℤ) := by
      refine ⟨(A / 2 ^ d : ℕ) - (B / 2 ^ d : ℕ), ?_⟩
      have hA : ((2 : ℤ) ^ d) * (A / 2 ^ d : ℕ) + (A % 2 ^ d : ℕ) = (A : ℤ) := by
        exact_mod_cast Nat.div_add_mod A (2 ^ d)
      have hB : ((2 : ℤ) ^ d) * (B / 2 ^ d : ℕ) + (B % 2 ^ d : ℕ) = (B : ℤ) := by
        exact_mod_cast Nat.div_add_mod B (2 ^ d)
      have hmodZ : ((A % 2 ^ d : ℕ) : ℤ) = ((B % 2 ^ d : ℕ) : ℤ) := by exact_mod_cast hmod
      linarith
    have hdiff : (A : ℤ) - (B : ℤ) =
        ∑ r : Fin (2 * d), sgnInt (sgn z r) * (blk z r.val : ℤ) := by
      dsimp only [A, B]
      rw [← Fin.sum_univ_eq_sum_range (f := fun r => (((out z).take (2 * d))[r]?.getD false).toNat * blk z r)]
      rw [← Fin.sum_univ_eq_sum_range (f := fun r => ((((out z).drop n).take (2 * d))[r]?.getD false).toNat * blk z r)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [sgn]
      cases h1 : ((out z).take (2 * d))[r.val]?.getD false <;>
        cases h2 : (((out z).drop n).take (2 * d))[r.val]?.getD false <;>
        simp [sgnInt]
    rwa [← hdiff]
  have hdvd₁ := hsum_dvd z₁ hscore₁
  have hdvd₂ := hsum_dvd z₂ hscore₂
  have hdvd_sub : ((2 : ℤ) ^ d) ∣
      (∑ r : Fin (2 * d), sgnInt (sgn z₁ r) * (blk z₁ r.val : ℤ)) -
      (∑ r : Fin (2 * d), sgnInt (sgn z₂ r) * (blk z₂ r.val : ℤ)) :=
    dvd_sub hdvd₁ hdvd₂
  have hblk_eq_ne : ∀ r : Fin (2 * d), r ≠ i → blk z₁ r.val = blk z₂ r.val := by
    intro r hri
    dsimp only [blk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j < d := Finset.mem_range.mp hj
    have hlt : 2 * d + r.val * d + j < n := idx_lt_n n r hjd
    have hlt' : 2 * d + (r.val * d + j) < n := by omega
    rw [drop_ofFn_getD z₁.1 (2 * d) (r.val * d + j) hlt',
      drop_ofFn_getD z₂.1 (2 * d) (r.val * d + j) hlt']
    have hnot : ¬(2 * d + i.val * d ≤ 2 * d + (r.val * d + j) ∧
        2 * d + (r.val * d + j) < 2 * d + i.val * d + d) := by
      intro ⟨hlo, hhi⟩
      have hne_val : r.val ≠ i.val := fun heq => hri (Fin.ext heq)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt_ri | hgt_ri
      · have : (r.val + 1) * d ≤ i.val * d := Nat.mul_le_mul_right d hlt_ri
        rw [Nat.add_mul, one_mul] at this
        omega
      · have : (i.val + 1) * d ≤ r.val * d := Nat.mul_le_mul_right d hgt_ri
        rw [Nat.add_mul, one_mul] at this
        omega
    rw [hout ⟨2 * d + (r.val * d + j), hlt'⟩ hnot]
  have hcollapse :
      (∑ r : Fin (2 * d), sgnInt (sgn z₁ r) * (blk z₁ r.val : ℤ)) -
      (∑ r : Fin (2 * d), sgnInt (sgn z₂ r) * (blk z₂ r.val : ℤ)) =
      sgnInt (sgn z₁ i) * ((blk z₁ i.val : ℤ) - (blk z₂ i.val : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin (2 * d),
        sgnInt (sgn z₁ r) * (blk z₁ r.val : ℤ) - sgnInt (sgn z₂ r) * (blk z₂ r.val : ℤ) =
        sgnInt (sgn z₁ r) * ((blk z₁ r.val : ℤ) - (blk z₂ r.val : ℤ)) := by
      intro r
      have hsgn_r : sgn z₁ r = sgn z₂ r := hsign r
      rw [hsgn_r]
      ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · intro r _ hri
      rw [hblk_eq_ne r hri, sub_self, mul_zero]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  rw [hcollapse] at hdvd_sub
  have hdvd_blk : ((2 : ℤ) ^ d) ∣ ((blk z₁ i.val : ℤ) - (blk z₂ i.val : ℤ)) := by
    cases hs : sgn z₁ i with
    | none => exact absurd hs hne
    | some b =>
      rw [hs] at hdvd_sub
      cases b
      · simp only [sgnInt, neg_one_mul, dvd_neg] at hdvd_sub
        exact hdvd_sub
      · simpa only [sgnInt, one_mul] using hdvd_sub
  have hblk_lt₁ : blk z₁ i.val < 2 ^ d := binSum_lt d _
  have hblk_lt₂ : blk z₂ i.val < 2 ^ d := binSum_lt d _
  have hblk_eq : blk z₁ i.val = blk z₂ i.val := by
    rcases hdvd_blk with ⟨c, hc⟩
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
    have hlt1 : ((blk z₁ i.val : ℤ) - (blk z₂ i.val : ℤ)) < (2 : ℤ) ^ d := by
      have : (blk z₁ i.val : ℤ) < (2 : ℤ) ^ d := by exact_mod_cast hblk_lt₁
      linarith
    have hgt1 : -((2 : ℤ) ^ d) < ((blk z₁ i.val : ℤ) - (blk z₂ i.val : ℤ)) := by
      have : (blk z₂ i.val : ℤ) < (2 : ℤ) ^ d := by exact_mod_cast hblk_lt₂
      linarith
    have hc0 : c = 0 := by
      by_contra hc_ne
      rcases Int.lt_or_gt_of_ne hc_ne with hneg | hpos
      · have : (2 : ℤ) ^ d * c ≤ -((2 : ℤ) ^ d) := by nlinarith
        linarith
      · have : (2 : ℤ) ^ d ≤ (2 : ℤ) ^ d * c := by nlinarith
        linarith
    rw [hc0, mul_zero] at hc
    omega
  have hbits_eq : ∀ j < d,
      ((List.ofFn z₁.1).drop (2 * d))[i.val * d + j]?.getD false =
      ((List.ofFn z₂.1).drop (2 * d))[i.val * d + j]?.getD false :=
    binSum_inj d _ _ hblk_eq
  ext j
  · by_cases hmem : 2 * d + i.val * d ≤ j.val ∧ j.val < 2 * d + i.val * d + d
    · let k := j.val - (2 * d + i.val * d)
      have hk : k < d := by omega
      have hj_eq : 2 * d + (i.val * d + k) = j.val := by omega
      have hlt' : 2 * d + (i.val * d + k) < n := by omega
      have hb := hbits_eq k hk
      rw [drop_ofFn_getD z₁.1 (2 * d) (i.val * d + k) hlt',
        drop_ofFn_getD z₂.1 (2 * d) (i.val * d + k) hlt'] at hb
      have hfin : (⟨2 * d + (i.val * d + k), hlt'⟩ : Fin n) = j := Fin.ext hj_eq
      rwa [hfin] at hb
    · exact hout j hmem
  · exact congrFun hsnd j

private lemma exists_diff_idx {l₁ l₂ : List Bool} {L : ℕ}
    (h1 : l₁.length = L) (h2 : l₂.length = L) (hne : l₁ ≠ l₂) :
    ∃ i : Fin L, l₁[i.val]?.getD false ≠ l₂[i.val]?.getD false := by
  by_contra hall
  push Not at hall
  apply hne
  refine List.ext_getElem (h1.trans h2.symm) fun idx hidx1 hidx2 => ?_
  have hidxL : idx < L := h1 ▸ hidx1
  have heq := hall ⟨idx, hidxL⟩
  rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at heq
  exact heq

end OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3.H1 := by
  open Finset in
  intro k
  obtain ⟨N, hN⟩ := OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.nat_poly_lt_64_ratio k
  refine ⟨N, fun n hn m out s hs => ?_⟩
  classical
  let d := n.sqrt / 2
  let Z := (Fin n → Bool) × (Fin m → Bool)
  let sign := fun (z : Z) (i : Fin (2 * d)) =>
    let u := ((out z).take (2 * d))[i.val]?.getD false
    let v := (((out z).drop n).take (2 * d))[i.val]?.getD false
    if u = v then none else some u
  let replace := fun (i : Fin (2 * d)) (z : Z) (t : Fin d → Bool) =>
    ((fun j : Fin n => if h : 2 * d + i.val * d ≤ j.val ∧ j.val < 2 * d + i.val * d + d then
      t ⟨j.val - (2 * d + i.val * d), by omega⟩ else z.1 j), z.2)
  let SigSet := (univ : Finset (Fin (2 * d) → Option Bool)).filter fun σ =>
    (∃ i, σ i ≠ none) ∧ 6 * (univ.filter fun i => σ i ≠ none).card ≤ d
  have h2d_le_n : 2 * d ≤ n := by
    have := OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.two_mul_d_add_sq_le n
    omega
  have hmem_SigSet : ∀ z ∈ s, sign z ∈ SigSet := by
    intro z hz
    have hhit := (hs z hz).1
    have hdist := (hs z hz).2
    have hlen : (out z).length = 2 * n := hhit.1
    have hne : (out z).take (2 * d) ≠ ((out z).drop n).take (2 * d) := hhit.2.1
    have hlen_u : ((out z).take (2 * d)).length = 2 * d := by
      rw [List.length_take, hlen]; omega
    have hlen_v : (((out z).drop n).take (2 * d)).length = 2 * d := by
      rw [List.length_take, List.length_drop, hlen]; omega
    obtain ⟨i₀, hi₀⟩ := OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.exists_diff_idx hlen_u hlen_v hne
    have hne_i₀ : sign z i₀ ≠ none := by
      simp only [sign, hi₀, ite_false, ne_eq, reduceCtorEq, not_false_eq_true]
    have hfilt_eq :
        (univ.filter fun i : Fin (2 * d) => sign z i ≠ none) =
        (univ.filter fun i : Fin (2 * d) =>
          ((out z).take (2 * d))[i.val]?.getD false ≠
          (((out z).drop n).take (2 * d))[i.val]?.getD false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sign]
      by_cases h : ((out z).take (2 * d))[i.val]?.getD false =
          (((out z).drop n).take (2 * d))[i.val]?.getD false
      · simp only [h, ite_true, ne_eq, not_true_eq_false]
      · simp only [h, ite_false, ne_eq, reduceCtorEq, not_false_eq_true]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, hne_i₀⟩, ?_⟩
    rw [hfilt_eq]
    exact hdist
  have hfiber_bound : ∀ σ ∈ SigSet, (s.filter fun z => sign z = σ).card * 2 ^ d ≤ 2 ^ (n + m) := by
    intro σ hσ
    obtain ⟨i, hi_ne⟩ := ((Finset.mem_filter.mp hσ).2).1
    let sσ := s.filter fun z => sign z = σ
    let Q := sσ ×ˢ (univ : Finset (Fin d → Bool))
    let ψ : Z × (Fin d → Bool) → Z := fun p => replace i p.1 p.2
    have hinj : Set.InjOn ψ (Q : Set (Z × (Fin d → Bool))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨z₁, t₁⟩
      rcases p₂ with ⟨z₂, t₂⟩
      simp only [Finset.mem_coe, Q, sσ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        and_true] at hp₁ hp₂
      rcases hp₁ with ⟨hz₁s, hsign₁⟩
      rcases hp₂ with ⟨hz₂s, hsign₂⟩
      have heq' : replace i z₁ t₁ = replace i z₂ t₂ := heq
      have hsnd : z₁.2 = z₂.2 := by simpa [replace] using congrArg Prod.snd heq'
      have hfst : (replace i z₁ t₁).1 = (replace i z₂ t₂).1 := congrArg Prod.fst heq'
      have ht_eq : t₁ = t₂ := by
        ext j
        have hlt : 2 * d + i.val * d + j.val < n :=
          OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.idx_lt_n n i j.isLt
        have hval := congrFun hfst ⟨2 * d + i.val * d + j.val, hlt⟩
        have hcond : 2 * d + i.val * d ≤ 2 * d + i.val * d + j.val ∧
            2 * d + i.val * d + j.val < 2 * d + i.val * d + d := ⟨by omega, by omega⟩
        simp only [replace, hcond, and_self, dite_true] at hval
        have hj_fin : (⟨2 * d + i.val * d + j.val - (2 * d + i.val * d), by omega⟩ : Fin d) = j :=
          Fin.ext (by dsimp only; omega)
        rwa [hj_fin] at hval
      have hout : ∀ j : Fin n,
          ¬(2 * d + i.val * d ≤ j.val ∧ j.val < 2 * d + i.val * d + d) → z₁.1 j = z₂.1 j := by
        intro j hnot
        have hval := congrFun hfst j
        simpa only [replace, hnot, dite_false] using hval
      have hsign_eq : sign z₁ = sign z₂ := hsign₁.trans hsign₂.symm
      have hne₁ : sign z₁ i ≠ none := by rw [hsign₁]; exact hi_ne
      have hz_eq : z₁ = z₂ :=
        OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.unique_block_of_hit out i z₁ z₂ hsnd hout
          (hs z₁ hz₁s).1.2.2 (hs z₂ hz₂s).1.2.2 (fun r => congrFun hsign_eq r) hne₁
      exact Prod.ext hz_eq ht_eq
    have hQ_card : Q.card = sσ.card * 2 ^ d := by
      simp [Q]
    have hhi : Q.card ≤ 2 ^ (n + m) := by
      have h1 : Q.card = (Q.image ψ).card := (Finset.card_image_of_injOn hinj).symm
      have h2 : (Q.image ψ).card ≤ Fintype.card Z := Finset.card_le_univ _
      have h3 : Fintype.card Z = 2 ^ (n + m) := by simp [Z, pow_add]
      omega
    simpa only [hQ_card] using hhi
  have hcover : s ⊆ SigSet.biUnion fun σ => s.filter fun z => sign z = σ := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨sign z, hmem_SigSet z hz, ?_⟩
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hs_le : s.card * 2 ^ d ≤ SigSet.card * 2 ^ (n + m) := by
    have h1 : s.card ≤ ∑ σ ∈ SigSet, (s.filter fun z => sign z = σ).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc s.card * 2 ^ d
        ≤ (∑ σ ∈ SigSet, (s.filter fun z => sign z = σ).card) * 2 ^ d := Nat.mul_le_mul_right _ h1
      _ = ∑ σ ∈ SigSet, (s.filter fun z => sign z = σ).card * 2 ^ d := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ ∈ SigSet, 2 ^ (n + m) := Finset.sum_le_sum fun σ hσ => hfiber_bound σ hσ
      _ = SigSet.card * 2 ^ (n + m) := by rw [Finset.sum_const, smul_eq_mul]
  have hSigSet6 : SigSet.card ^ 6 ≤ 63 ^ d :=
    OMA.P_ne_NP_R4_H1_R4_H2_R3_H1_Proof.sparse_sign_card_pow_six_le d
  obtain ⟨hn_pos, h63_lt⟩ := hN n hn
  have hnat6_lt : (s.card * n ^ k) ^ 6 < (2 ^ (n + m)) ^ 6 := by
    have h64_eq : (2 ^ d) ^ 6 = 64 ^ d := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have h1 : (s.card * n ^ k) ^ 6 * 64 ^ d < (2 ^ (n + m)) ^ 6 * 64 ^ d := by
      calc (s.card * n ^ k) ^ 6 * 64 ^ d
          = (s.card * 2 ^ d) ^ 6 * n ^ (6 * k) := by
              rw [mul_pow, mul_pow, h64_eq, ← pow_mul, Nat.mul_comm k 6]; ring
        _ ≤ (SigSet.card * 2 ^ (n + m)) ^ 6 * n ^ (6 * k) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs_le 6)
        _ = (2 ^ (n + m)) ^ 6 * (SigSet.card ^ 6 * n ^ (6 * k)) := by rw [mul_pow]; ring
        _ ≤ (2 ^ (n + m)) ^ 6 * (63 ^ d * n ^ (6 * k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSigSet6)
        _ < (2 ^ (n + m)) ^ 6 * 64 ^ d :=
              Nat.mul_lt_mul_of_pos_left h63_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
    exact Nat.lt_of_mul_lt_mul_right h1
  have hnat_lt : s.card * n ^ k < 2 ^ (n + m) := by
    by_contra hge
    have hle : 2 ^ (n + m) ≤ s.card * n ^ k := Nat.le_of_not_lt hge
    have hpow : (2 ^ (n + m)) ^ 6 ≤ (s.card * n ^ k) ^ 6 := Nat.pow_le_pow_left hle 6
    omega
  have hQ_lt : (s.card : ℚ) * (n : ℚ) ^ k < (2 : ℚ) ^ (n + m) := by
    exact_mod_cast hnat_lt
  have hden1 : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  have hden2 : (0 : ℚ) < (n : ℚ) ^ k := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  simpa only [one_mul] using hQ_lt
