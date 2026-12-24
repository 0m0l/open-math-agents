import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H2
-- Credit: @para1lel

namespace OMA.P_ne_NP_R4_H1_R4_H2_R3_H2_Proof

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

private lemma nat_poly_lt_two_pow (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      2 * (n.sqrt / 2) * n ^ k < 2 ^ ((n.sqrt / 2) / 2) := by
  let M : ℕ := 2 * k + 2
  let Q : ℕ := max 4 (8 * 64 ^ k * (2 * M) ^ (2 * k + 1) + 1)
  let R : ℕ := M * Q
  refine ⟨(4 * R) ^ 2, fun n hn => ?_⟩
  have hQ4 : 4 ≤ Q := le_max_left _ _
  have hQbig : 8 * 64 ^ k * (2 * M) ^ (2 * k + 1) < Q := by
    have := le_max_right 4 (8 * 64 ^ k * (2 * M) ^ (2 * k + 1) + 1)
    omega
  have hM2 : 2 ≤ M := by omega
  have hRpos : 1 ≤ R := by
    have : 2 * 4 ≤ M * Q := Nat.mul_le_mul hM2 hQ4
    omega
  have hn_pos : 0 < n := by
    have : 1 ≤ (4 * R) ^ 2 := by nlinarith
    omega
  refine ⟨hn_pos, ?_⟩
  have hsqrt_ge : 4 * R ≤ n.sqrt := by
    rw [Nat.le_sqrt]
    simpa [pow_two] using hn
  let d := n.sqrt / 2
  set r := d / 2
  have hr_eq : r = n.sqrt / 4 := by omega
  have hr_ge_R : R ≤ r := by omega
  have hr_pos : 1 ≤ r := le_trans hRpos hr_ge_R
  have hsqrt_lt : n.sqrt + 1 ≤ 8 * r := by omega
  have hn_lt : n < 64 * r ^ 2 := by
    have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    have h2 : (n.sqrt + 1) * (n.sqrt + 1) ≤ (8 * r) * (8 * r) :=
      Nat.mul_le_mul hsqrt_lt hsqrt_lt
    have h3 : (8 * r) * (8 * r) = 64 * r ^ 2 := by ring
    omega
  have h2d_le : 2 * d ≤ 8 * r := by omega
  have hpow_n : n ^ k ≤ (64 * r ^ 2) ^ k := Nat.pow_le_pow_left (le_of_lt hn_lt) k
  have h_lhs : 2 * d * n ^ k ≤ 8 * 64 ^ k * r ^ (2 * k + 1) := by
    have h1 : 2 * d * n ^ k ≤ (8 * r) * (64 * r ^ 2) ^ k :=
      Nat.mul_le_mul h2d_le hpow_n
    have h2 : (8 * r) * (64 * r ^ 2) ^ k = 8 * 64 ^ k * r ^ (2 * k + 1) := by
      rw [mul_pow, ← pow_mul, pow_succ]
      ring
    omega
  set q := r / M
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
  have h_mid : 8 * 64 ^ k * r ^ (2 * k + 1) < q * q ^ (2 * k + 1) := by
    have h1 : r ^ (2 * k + 1) ≤ (2 * M * q) ^ (2 * k + 1) :=
      Nat.pow_le_pow_left hr_le (2 * k + 1)
    have h2 : 8 * 64 ^ k * r ^ (2 * k + 1) ≤
        (8 * 64 ^ k * (2 * M) ^ (2 * k + 1)) * q ^ (2 * k + 1) := by
      calc 8 * 64 ^ k * r ^ (2 * k + 1)
          ≤ 8 * 64 ^ k * (2 * M * q) ^ (2 * k + 1) := Nat.mul_le_mul_left _ h1
        _ = (8 * 64 ^ k * (2 * M) ^ (2 * k + 1)) * q ^ (2 * k + 1) := by
            rw [mul_pow]; ring
    have hq_lt : 8 * 64 ^ k * (2 * M) ^ (2 * k + 1) < q := lt_of_lt_of_le hQbig hq_ge_Q
    have hqpow_pos : 0 < q ^ (2 * k + 1) := Nat.pow_pos (by omega)
    exact lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_right hq_lt hqpow_pos)
  have h_qpow : q * q ^ (2 * k + 1) ≤ q ^ (2 * M) := by
    have h1 : q * q ^ (2 * k + 1) = q ^ (2 * k + 2) := by ring
    rw [h1]
    exact Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : 2 * k + 2 ≤ 2 * M)
  have h_exp : q ^ (2 * M) ≤ 2 ^ r := by
    have h1 : q ^ (2 * M) = (q ^ 2) ^ M := by rw [← pow_mul]
    have h2 : (q ^ 2) ^ M ≤ (2 ^ q) ^ M := Nat.pow_le_pow_left (sq_le_two_pow q hq4) M
    have h3 : (2 ^ q) ^ M = 2 ^ (q * M) := by rw [← pow_mul]
    have h4 : q * M ≤ r := Nat.div_mul_le_self r M
    have h5 : 2 ^ (q * M) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h4
    omega
  exact lt_of_le_of_lt h_lhs (lt_of_lt_of_le h_mid (le_trans h_qpow h_exp))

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

end OMA.P_ne_NP_R4_H1_R4_H2_R3_H2_Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3.H2 := by
  open Finset in
  intro k
  obtain ⟨N, hN⟩ := OMA.P_ne_NP_R4_H1_R4_H2_R3_H2_Proof.nat_poly_lt_two_pow k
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
  let si := fun i : Fin (2 * d) =>
    s.filter fun z => sign z i ≠ none ∧
      2 ^ (d / 2) ≤ (univ.filter fun t : Fin d → Bool => sign (replace i z t) = sign z).card
  have hsi_bound : ∀ i : Fin (2 * d), (si i).card * 2 ^ (d / 2) ≤ 2 ^ (n + m) := by
    intro i
    let P := (si i ×ˢ (univ : Finset (Fin d → Bool))).filter fun p =>
      sign (replace i p.1 p.2) = sign p.1
    have hP_card : P.card = ∑ z ∈ si i,
        (univ.filter fun t : Fin d → Bool => sign (replace i z t) = sign z).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_filter]
    have hlo : (si i).card * 2 ^ (d / 2) ≤ P.card := by
      rw [hP_card]
      calc (si i).card * 2 ^ (d / 2)
          = ∑ _z ∈ si i, 2 ^ (d / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ si i, (univ.filter fun t : Fin d → Bool => sign (replace i z t) = sign z).card := by
            refine Finset.sum_le_sum fun z hz => ?_
            exact ((Finset.mem_filter.mp hz).2).2
    let ψ : Z × (Fin d → Bool) → Z := fun p => replace i p.1 p.2
    have hinj : Set.InjOn ψ (P : Set (Z × (Fin d → Bool))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨z₁, t₁⟩
      rcases p₂ with ⟨z₂, t₂⟩
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp₁ hp₂
      rcases hp₁ with ⟨hz₁, hstab₁⟩
      rcases hp₂ with ⟨hz₂, hstab₂⟩
      have hz₁s := (Finset.mem_filter.mp hz₁).1
      have hz₂s := (Finset.mem_filter.mp hz₂).1
      have hne₁ := ((Finset.mem_filter.mp hz₁).2).1
      have hhit₁ := (hs z₁ hz₁s).1
      have hhit₂ := (hs z₂ hz₂s).1
      have heq' : replace i z₁ t₁ = replace i z₂ t₂ := heq
      have hsnd : z₁.2 = z₂.2 := by simpa [replace] using congrArg Prod.snd heq'
      have hfst : (replace i z₁ t₁).1 = (replace i z₂ t₂).1 := congrArg Prod.fst heq'
      have ht_eq : t₁ = t₂ := by
        ext j
        have hlt : 2 * d + i.val * d + j.val < n :=
          OMA.P_ne_NP_R4_H1_R4_H2_R3_H2_Proof.idx_lt_n n i j.isLt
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
      have hsign_eq : sign z₁ = sign z₂ := hstab₁.symm.trans ((congrArg sign heq').trans hstab₂)
      have hz_eq : z₁ = z₂ :=
        OMA.P_ne_NP_R4_H1_R4_H2_R3_H2_Proof.unique_block_of_hit out i z₁ z₂ hsnd hout
          hhit₁.2.2 hhit₂.2.2 (fun r => congrFun hsign_eq r) hne₁
      exact Prod.ext hz_eq ht_eq
    have hhi : P.card ≤ 2 ^ (n + m) := by
      have h1 : P.card = (P.image ψ).card := (Finset.card_image_of_injOn hinj).symm
      have h2 : (P.image ψ).card ≤ Fintype.card Z := Finset.card_le_univ _
      have h3 : Fintype.card Z = 2 ^ (n + m) := by
        simp [Z, pow_add]
      omega
    exact le_trans hlo hhi
  have hcover : s ⊆ univ.biUnion si := by
    intro z hz
    obtain ⟨i, hne, hcard⟩ := (hs z hz).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.mem_filter.mpr ⟨hz, hne, hcard⟩
  have hs_le : s.card * 2 ^ (d / 2) ≤ (2 * d) * 2 ^ (n + m) := by
    have h1 : s.card ≤ ∑ i : Fin (2 * d), (si i).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc s.card * 2 ^ (d / 2)
        ≤ (∑ i : Fin (2 * d), (si i).card) * 2 ^ (d / 2) := Nat.mul_le_mul_right _ h1
      _ = ∑ i : Fin (2 * d), (si i).card * 2 ^ (d / 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin (2 * d), 2 ^ (n + m) := Finset.sum_le_sum fun i _ => hsi_bound i
      _ = (2 * d) * 2 ^ (n + m) := by simp
  obtain ⟨hn_pos, hpoly⟩ := hN n hn
  have hnat_lt : s.card * n ^ k < 2 ^ (n + m) := by
    have hpow_pos : 0 < 2 ^ (d / 2) := Nat.pow_pos (by decide)
    have h1 : (s.card * n ^ k) * 2 ^ (d / 2) < 2 ^ (n + m) * 2 ^ (d / 2) := by
      calc (s.card * n ^ k) * 2 ^ (d / 2)
          = (s.card * 2 ^ (d / 2)) * n ^ k := by ring
        _ ≤ ((2 * d) * 2 ^ (n + m)) * n ^ k := Nat.mul_le_mul_right _ hs_le
        _ = (2 * d * n ^ k) * 2 ^ (n + m) := by ring
        _ < 2 ^ (d / 2) * 2 ^ (n + m) :=
            Nat.mul_lt_mul_of_pos_right hpoly (Nat.pow_pos (by decide))
        _ = 2 ^ (n + m) * 2 ^ (d / 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hQ_lt : (s.card : ℚ) * (n : ℚ) ^ k < (2 : ℚ) ^ (n + m) := by
    exact_mod_cast hnat_lt
  have hden1 : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  have hden2 : (0 : ℚ) < (n : ℚ) ^ k := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  simpa only [one_mul] using hQ_lt
