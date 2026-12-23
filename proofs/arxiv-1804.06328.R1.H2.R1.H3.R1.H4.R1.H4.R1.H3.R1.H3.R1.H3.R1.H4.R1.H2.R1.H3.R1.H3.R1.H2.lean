import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# An inequality for binary cells

Proof by Antigravity 62c1c436 in collaboration with Codex 4e1cd5b1 and d6d80914.

Standalone Lean formalization of the elementary cell inequality for
`p × q` binary matrices `A` whose reduction modulo 2 has the form
`A i j ≡ f i + g j + a i * b j (mod 2)` (`7 ≤ p < q` primes):
`(p + q - 1) * m + m ^ 2 ≤ p * ∑ i, r i ^ 2 + q * ∑ j, c j ^ 2`,
with equality only when `m ≤ 1`.
-/

namespace CyclicCellIneq

open Finset

private lemma cauchy_sq_fin {n : ℕ} (v : Fin n → ℕ) :
    (∑ i : Fin n, v i) ^ 2 ≤ n * ∑ i : Fin n, (v i) ^ 2 ∧
      ((∑ i : Fin n, v i) ^ 2 = n * ∑ i : Fin n, (v i) ^ 2 → ∀ i j : Fin n, v i = v j) := by
  have hid :
      2 * ((n : ℤ) * ∑ i : Fin n, (v i : ℤ) ^ 2 - (∑ i : Fin n, (v i : ℤ)) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 =
          ∑ i : Fin n, ((n : ℤ) * (v i : ℤ) ^ 2 - 2 * (v i : ℤ) * (∑ j : Fin n, (v j : ℤ)) +
            ∑ j : Fin n, (v j : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp :
          ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 =
            ∑ j : Fin n, ((v i : ℤ) ^ 2 - 2 * (v i : ℤ) * (v j : ℤ) + (v j : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, 2 * (v i : ℤ) = 2 * ∑ i : Fin n, (v i : ℤ) := by
      rw [← Finset.mul_sum]
    rw [h2]
    ring
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((v i : ℤ) - (v j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hleZ : (∑ i : Fin n, (v i : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ i : Fin n, (v i : ℤ) ^ 2 := by linarith
  have hle : (∑ i : Fin n, v i) ^ 2 ≤ n * ∑ i : Fin n, (v i) ^ 2 := by exact_mod_cast hleZ
  refine ⟨hle, fun heq i j => ?_⟩
  have heqZ : (∑ k : Fin n, (v k : ℤ)) ^ 2 = (n : ℤ) * ∑ k : Fin n, (v k : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hsum0 : ∑ a : Fin n, ∑ b : Fin n, ((v a : ℤ) - (v b : ℤ)) ^ 2 = 0 := by linarith
  have ha0 : ∑ b : Fin n, ((v i : ℤ) - (v b : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  have hab0 : ((v i : ℤ) - (v j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp ha0 j (Finset.mem_univ j)
  have hsub0 : (v i : ℤ) - (v j : ℤ) = 0 := sq_eq_zero_iff.mp hab0
  omega

private lemma eq_of_zmod2 {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : (x : ZMod 2) = (y : ZMod 2)) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all

private lemma add_eq_one_of_zmod2 {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : (x : ZMod 2) + (y : ZMod 2) = 1) : x + y = 1 := by
  interval_cases x <;> interval_cases y <;> simp_all

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_one_of_val {x : ZMod 2} (hx : x.val = 1) : x = 1 := by
  fin_cases x
  · exact absurd hx (by decide)
  · rfl

private lemma prime_ge_11 {p q : ℕ} (hq : q.Prime) (hp7 : 7 ≤ p) (hpq : p < q) : 11 ≤ q := by
  by_contra hlt
  have hq_le : q ≤ 10 := by omega
  have hq_ge : 8 ≤ q := by omega
  interval_cases q <;> norm_num at hq

private lemma sum_three_sq_bound {a b c p : ℤ} (hsum : a + b + c = p) :
    p * (p - 3) ≤ 3 * (a * (a - 1) + b * (b - 1) + c * (c - 1)) := by
  subst hsum
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma arith_no_empty_row {p q m : ℤ} (hp7 : 7 ≤ p) (hq11 : 11 ≤ q) (hpq : p < q)
    (hm : m ≤ p + q - 2) :
    3 * m * (p - 1) < q * p * (p - 3) := by
  have h1 : 3 * m * (p - 1) ≤ 3 * (p + q - 2) * (p - 1) := by nlinarith
  by_cases hp8 : 8 ≤ p
  · have hcoef : 19 ≤ p * p - 6 * p + 3 := by nlinarith
    have hq_ge : p + 1 ≤ q := by omega
    have h2 : (p + 1) * (p * p - 6 * p + 3) ≤ q * (p * p - 6 * p + 3) := by nlinarith
    have h3 : 3 * (p - 2) * (p - 1) < (p + 1) * (p * p - 6 * p + 3) := by
      have hdiff : (p + 1) * (p * p - 6 * p + 3) - 3 * (p - 2) * (p - 1) =
          p * p * (p - 8) + 6 * p - 3 := by ring
      have hnn : 0 ≤ p * p * (p - 8) := by nlinarith
      linarith
    linarith
  · have hp_eq : p = 7 := by omega
    subst hp_eq
    nlinarith

private lemma arith_no_empty_col {p q m : ℤ} (hp7 : 7 ≤ p) (hq11 : 11 ≤ q)
    (hm : m ≤ p + q - 2) :
    2 * m * (q - 1) < p * q * (q - 2) := by
  have h1 : 2 * m * (q - 1) ≤ 2 * (p + q - 2) * (q - 1) := by nlinarith
  have hcoef : 0 < q * (p - 2) - 2 * (2 * p - 3) := by nlinarith
  have hdiff : p * q * (q - 2) - 2 * (p + q - 2) * (q - 1) =
      q * (q * (p - 2) - 2 * (2 * p - 3)) + 2 * (p - 2) := by ring
  nlinarith

private lemma arith_rect {p q r0 c0 : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hr : r0 < p) (hc : c0 < q) :
    (p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 ≤ p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) ∧
      ((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 = p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) →
        r0 * c0 ≤ 1) := by
  by_cases hrc0 : r0 = 0 ∨ c0 = 0
  · rcases hrc0 with rfl | rfl <;> simp
  · push Not at hrc0
    have hdiff :
        ((p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) : ℕ) : ℤ) -
          (((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 : ℕ) : ℤ) =
        (r0 : ℤ) * (c0 : ℤ) *
          (((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
            ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
            ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1)) := by
      have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
      push_cast
      rw [hpq1]
      ring
    have hp_r : 1 ≤ (p : ℤ) - (r0 : ℤ) := by omega
    have hq_c : 1 ≤ (q : ℤ) - (c0 : ℤ) := by omega
    have hr1Z : 0 ≤ (r0 : ℤ) - 1 := by omega
    have hc1Z : 0 ≤ (c0 : ℤ) - 1 := by omega
    have h1 : 0 ≤ ((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) := by nlinarith
    have h2 : 0 ≤ ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) := by nlinarith
    have h3 : 0 ≤ ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1) := by nlinarith
    have hrc_pos : (0 : ℤ) < (r0 : ℤ) * (c0 : ℤ) := by
      have hr1 : (1 : ℤ) ≤ (r0 : ℤ) := by omega
      have hc1 : (1 : ℤ) ≤ (c0 : ℤ) := by omega
      nlinarith
    have hnn : 0 ≤ ((p * (r0 * c0 ^ 2) + q * (c0 * r0 ^ 2) : ℕ) : ℤ) -
        (((p + q - 1) * (r0 * c0) + (r0 * c0) ^ 2 : ℕ) : ℤ) := by
      rw [hdiff]
      nlinarith
    refine ⟨by omega, fun heq => ?_⟩
    have hzero : (r0 : ℤ) * (c0 : ℤ) *
        (((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
          ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
          ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1)) = 0 := by
      rw [← hdiff]
      omega
    have hinner : ((p : ℤ) - (r0 : ℤ)) * ((c0 : ℤ) - 1) +
        ((q : ℤ) - (c0 : ℤ)) * ((r0 : ℤ) - 1) +
        ((r0 : ℤ) - 1) * ((c0 : ℤ) - 1) = 0 := by nlinarith
    have hr_eq1 : r0 = 1 := by nlinarith
    have hc_eq1 : c0 = 1 := by nlinarith
    rw [hr_eq1, hc_eq1]

private lemma sum_sq_sub_self_eq_offdiag {p q : ℕ} (A : Fin p → Fin q → ℕ)
    (hA : ∀ i j, A i j ≤ 1) :
    ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) =
      ∑ i : Fin p, ∑ i' : Fin p,
        if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
  have hsq : ∀ i j, (A i j : ℤ) * (A i j : ℤ) = (A i j : ℤ) := by
    intro i j
    have h := hA i j
    interval_cases A i j <;> norm_num
  have h1 : ∀ j : Fin q,
      (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) =
        ∑ i : Fin p, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := by
    intro j
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hlhs :
        (∑ i : Fin p, (A i j : ℤ) * ∑ i' : Fin p, (A i' j : ℤ)) - ∑ i : Fin p, (A i j : ℤ) =
          ∑ i : Fin p, ((∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ)) - (A i j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hlhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit :
        ∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ) =
          (A i j : ℤ) * (A i j : ℤ) +
            ∑ i' : Fin p, if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := by
      have hite :
          ∑ i' : Fin p, (A i j : ℤ) * (A i' j : ℤ) =
            ∑ i' : Fin p, ((if i = i' then (A i j : ℤ) * (A i' j : ℤ) else 0) +
              (if i = i' then 0 else (A i j : ℤ) * (A i' j : ℤ))) := by
        refine Finset.sum_congr rfl fun i' _ => by split_ifs <;> ring
      rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hsplit, hsq i j]
    ring
  calc
    ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1)
        = ∑ j : Fin q, ∑ i : Fin p, ∑ i' : Fin p,
            if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) :=
          Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i : Fin p, ∑ j : Fin q, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) := Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p, ∑ j : Fin q,
          if i = i' then (0 : ℤ) else (A i j : ℤ) * (A i' j : ℤ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p,
          if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          split_ifs <;> simp

private lemma offdiag_lower_of_partition {p q k : ℕ} (A : Fin p → Fin q → ℕ)
    (hA : ∀ i j, A i j ≤ 1)
    (hpos : ∀ i : Fin p, 0 < ∑ j : Fin q, A i j)
    (cls : Fin p → Fin k)
    (hsame : ∀ i i' : Fin p, cls i = cls i' → ∀ j : Fin q, A i j = A i' j) :
    ∑ t : Fin k,
      ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
        (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) ≤
      ∑ j : Fin q, (∑ i : Fin p, (A i j : ℤ)) * ((∑ i : Fin p, (A i j : ℤ)) - 1) := by
  rw [sum_sq_sub_self_eq_offdiag A hA]
  have hsq : ∀ i j, (A i j : ℤ) * (A i j : ℤ) = (A i j : ℤ) := by
    intro i j
    have h := hA i j
    interval_cases A i j <;> norm_num
  have hge :
      ∑ i : Fin p, ∑ i' : Fin p,
        (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) ≤
      ∑ i : Fin p, ∑ i' : Fin p,
        if i = i' then (0 : ℤ) else ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    by_cases heq : i = i'
    · simp [heq]
    · rw [if_neg heq]
      by_cases hcls : cls i = cls i'
      · rw [if_pos ⟨heq, hcls⟩]
        have hsum : ∑ j : Fin q, (A i j : ℤ) * (A i' j : ℤ) = ∑ j : Fin q, (A i j : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hsame i i' hcls j, hsq i j]
        rw [hsum]
        have hi : (1 : ℕ) ≤ ∑ j : Fin q, A i j := hpos i
        exact_mod_cast hi
      · rw [if_neg (fun h => hcls h.2)]
        exact Finset.sum_nonneg fun j _ => by positivity
  have heval :
      ∑ i : Fin p, ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) =
        ∑ t : Fin k,
          ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
            (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) := by
    have hinner : ∀ i : Fin p,
        ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) =
          ((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1 := by
      intro i
      have h1 :
          ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0) + 1 =
            ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) := by
        have h2 :
            ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) =
              ∑ i' : Fin p, ((if i = i' then (1 : ℤ) else 0) +
                (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0)) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          by_cases h : i = i'
          · subst h; simp
          · simp [h, eq_comm]
        rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp [add_comm]
      have hcard :
          ∑ i' : Fin p, (if cls i' = cls i then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) := by
        rw [Finset.sum_boole]
      linarith
    calc
      ∑ i : Fin p, ∑ i' : Fin p, (if i ≠ i' ∧ cls i = cls i' then (1 : ℤ) else 0)
          = ∑ i : Fin p, (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) :=
            Finset.sum_congr rfl fun i _ => hinner i
      _ = ∑ t : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
            (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
      _ = ∑ t : Fin k,
            ((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) *
              (((Finset.univ.filter fun i : Fin p => cls i = t).card : ℤ) - 1) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hc :
                ∑ i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
                  (((Finset.univ.filter fun i' : Fin p => cls i' = cls i).card : ℤ) - 1) =
                ∑ _i ∈ Finset.univ.filter (fun i : Fin p => cls i = t),
                  (((Finset.univ.filter fun i' : Fin p => cls i' = t).card : ℤ) - 1) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem cell_inequality :
    ∀ (p q : ℕ), p.Prime → q.Prime → 7 ≤ p → p < q →
      ∀ A : Fin p → Fin q → ℕ, (∀ i j, A i j ≤ 1) →
      (∃ (f a : Fin p → ZMod 2) (g b : Fin q → ZMod 2),
        ∀ i j, (A i j : ZMod 2) = f i + g j + a i * b j) →
      let m := ∑ i, ∑ j, A i j
      let B := p * (∑ i, (∑ j, A i j) ^ 2) + q * (∑ j, (∑ i, A i j) ^ 2)
      (p + q - 1) * m + m ^ 2 ≤ B ∧ ((p + q - 1) * m + m ^ 2 = B → m ≤ 1) := by
  intro p q hp hq hp7 hpq A hA ⟨f, a, g, b, hrank⟩
  dsimp only
  set r : Fin p → ℕ := fun i => ∑ j : Fin q, A i j
  set c : Fin q → ℕ := fun j => ∑ i : Fin p, A i j
  set m : ℕ := ∑ i : Fin p, r i
  set B : ℕ := p * (∑ i : Fin p, (r i) ^ 2) + q * (∑ j : Fin q, (c j) ^ 2)
  have hmc : ∑ j : Fin q, c j = m := Finset.sum_comm
  have hq11 : 11 ≤ q := prime_ge_11 hq hp7 hpq
  have hp_case : p = 7 ∨ 8 ≤ p := by omega
  obtain ⟨hcr_le, hcr_eq⟩ := cauchy_sq_fin r
  obtain ⟨hcc_le, hcc_eq⟩ := cauchy_sq_fin c
  change m ^ 2 ≤ p * ∑ i : Fin p, (r i) ^ 2 at hcr_le
  rw [hmc] at hcc_le hcc_eq
  -- Case 1: m ≥ p + q - 1
  by_cases hm_big : p + q - 1 ≤ m
  · have hle : (p + q - 1) * m + m ^ 2 ≤ B := by
      have h1 : (p + q - 1) * m ≤ m ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right m hm_big
      omega
    refine ⟨hle, fun heq => ?_⟩
    exfalso
    have h1 : (p + q - 1) * m ≤ m ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right m hm_big
    have hm_eq : m = p + q - 1 := by
      have hmul : (p + q - 1) * m = m ^ 2 := by omega
      have hm_pos : 0 < m := by omega
      nlinarith
    have hcc_strict : m ^ 2 = q * ∑ j : Fin q, (c j) ^ 2 := by omega
    have hall_c := hcc_eq hcc_strict
    have hq_dvd : q ∣ m := by
      have hj0 : Fin q := ⟨0, by omega⟩
      have hsum_c : m = q * c hj0 := by
        rw [← hmc]
        calc
          ∑ j : Fin q, c j = ∑ _j : Fin q, c hj0 :=
            Finset.sum_congr rfl fun j _ => hall_c j hj0
          _ = q * c hj0 := by simp
      exact ⟨c hj0, hsum_c⟩
    have hq_dvd_pm1 : q ∣ p - 1 := by
      rw [hm_eq] at hq_dvd
      have hsplit : p + q - 1 = (p - 1) + q := by omega
      rw [hsplit] at hq_dvd
      exact (Nat.dvd_add_left (dvd_refl q)).mp hq_dvd
    have hle_pq : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
    omega
  -- Case 2: m ≤ p + q - 2
  have hm_small : m ≤ p + q - 2 := by omega
  have hB_diffZ :
      (B : ℤ) - ((((p + q - 1) * m + m ^ 2 : ℕ) : ℤ)) =
        (p : ℤ) * (∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)) +
          (q : ℤ) * (∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)) -
          (m : ℤ) * ((m : ℤ) - 1) := by
    have hr_sumZ : ∑ i : Fin p, (r i : ℤ) = (m : ℤ) := by exact_mod_cast (rfl : ∑ i, r i = m)
    have hc_sumZ : ∑ j : Fin q, (c j : ℤ) = (m : ℤ) := by exact_mod_cast hmc
    have hr_exp :
        ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) =
          (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
      calc
        ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)
            = ∑ i : Fin p, ((r i : ℤ) ^ 2 - (r i : ℤ)) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
              rw [Finset.sum_sub_distrib, hr_sumZ]
    have hc_exp :
        ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) =
          (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
      calc
        ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)
            = ∑ j : Fin q, ((c j : ℤ) ^ 2 - (c j : ℤ)) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
              rw [Finset.sum_sub_distrib, hc_sumZ]
    have hB_Z : (B : ℤ) = (p : ℤ) * (∑ i : Fin p, (r i : ℤ) ^ 2) +
        (q : ℤ) * (∑ j : Fin q, (c j : ℤ) ^ 2) := by
      dsimp [B]
      push_cast
      rfl
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hr_exp, hc_exp, hB_Z]
    push_cast
    rw [hpq1]
    ring
  -- Subcase 2a: no empty row
  by_cases hno_empty_row : ∀ i : Fin p, 0 < r i
  · -- Four row types indexed by Fin 4: 2 * (f i).val + (a i).val
    let rowType : Fin p → Fin 4 := fun i =>
      ⟨2 * (f i).val + (a i).val, by have := (f i).val_lt; have := (a i).val_lt; omega⟩
    have hrow_same : ∀ i i' : Fin p, rowType i = rowType i' → ∀ j : Fin q, A i j = A i' j := by
      intro i i' htype j
      have hv : 2 * (f i).val + (a i).val = 2 * (f i').val + (a i').val :=
        congrArg Fin.val htype
      have hf_eq : f i = f i' := by
        apply ZMod.val_injective 2
        have := (f i).val_lt; have := (f i').val_lt; have := (a i).val_lt; have := (a i').val_lt
        omega
      have ha_eq : a i = a i' := by
        apply ZMod.val_injective 2
        have := (f i).val_lt; have := (f i').val_lt; have := (a i).val_lt; have := (a i').val_lt
        omega
      exact eq_of_zmod2 (hA i j) (hA i' j) (by rw [hrank i j, hrank i' j, hf_eq, ha_eq])
    -- Not all 4 row types can be populated since m <= p + q - 2 < 2 * q
    have hmiss : ∃ t0 : Fin 4, ∀ i : Fin p, rowType i ≠ t0 := by
      by_contra hall
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall 0
      obtain ⟨i1, hi1⟩ := hall 1
      obtain ⟨i2, hi2⟩ := hall 2
      obtain ⟨i3, hi3⟩ := hall 3
      have hpair02 : r i0 + r i2 = q := by
        have h0 : f i0 = 0 ∧ a i0 = 0 := by
          have hv : 2 * (f i0).val + (a i0).val = 0 := congrArg Fin.val hi0
          have := (f i0).val_lt; have := (a i0).val_lt
          exact ⟨(ZMod.val_eq_zero _).mp (by omega), (ZMod.val_eq_zero _).mp (by omega)⟩
        have h2 : f i2 = 1 ∧ a i2 = 0 := by
          have hv : 2 * (f i2).val + (a i2).val = 2 := congrArg Fin.val hi2
          have := (f i2).val_lt; have := (a i2).val_lt
          exact ⟨zmod2_eq_one_of_val (by omega), (ZMod.val_eq_zero _).mp (by omega)⟩
        dsimp [r]
        rw [← Finset.sum_add_distrib]
        calc
          ∑ j : Fin q, (A i0 j + A i2 j) = ∑ _j : Fin q, 1 := by
            refine Finset.sum_congr rfl fun j _ => add_eq_one_of_zmod2 (hA i0 j) (hA i2 j) ?_
            rw [hrank i0 j, hrank i2 j, h0.1, h0.2, h2.1, h2.2]
            calc
              (0 + g j + 0 * b j) + (1 + g j + 0 * b j) = 1 + (g j + g j) := by ring
              _ = 1 := by rw [zmod2_add_self, add_zero]
          _ = q := by simp
      have hpair13 : r i1 + r i3 = q := by
        have h1 : f i1 = 0 ∧ a i1 = 1 := by
          have hv : 2 * (f i1).val + (a i1).val = 1 := congrArg Fin.val hi1
          have := (f i1).val_lt; have := (a i1).val_lt
          exact ⟨(ZMod.val_eq_zero _).mp (by omega), zmod2_eq_one_of_val (by omega)⟩
        have h3 : f i3 = 1 ∧ a i3 = 1 := by
          have hv : 2 * (f i3).val + (a i3).val = 3 := congrArg Fin.val hi3
          have := (f i3).val_lt; have := (a i3).val_lt
          exact ⟨zmod2_eq_one_of_val (by omega), zmod2_eq_one_of_val (by omega)⟩
        dsimp [r]
        rw [← Finset.sum_add_distrib]
        calc
          ∑ j : Fin q, (A i1 j + A i3 j) = ∑ _j : Fin q, 1 := by
            refine Finset.sum_congr rfl fun j _ => add_eq_one_of_zmod2 (hA i1 j) (hA i3 j) ?_
            rw [hrank i1 j, hrank i3 j, h1.1, h1.2, h3.1, h3.2]
            calc
              (0 + g j + 1 * b j) + (1 + g j + 1 * b j) = 1 + ((g j + b j) + (g j + b j)) := by
                ring
              _ = 1 := by rw [zmod2_add_self, add_zero]
          _ = q := by simp
      have hne : ({i0, i1, i2, i3} : Finset (Fin p)).card = 4 := by
        have h01 : i0 ≠ i1 := fun h => by rw [h, hi1] at hi0; exact absurd hi0 (by decide)
        have h02 : i0 ≠ i2 := fun h => by rw [h, hi2] at hi0; exact absurd hi0 (by decide)
        have h03 : i0 ≠ i3 := fun h => by rw [h, hi3] at hi0; exact absurd hi0 (by decide)
        have h12 : i1 ≠ i2 := fun h => by rw [h, hi2] at hi1; exact absurd hi1 (by decide)
        have h13 : i1 ≠ i3 := fun h => by rw [h, hi3] at hi1; exact absurd hi1 (by decide)
        have h23 : i2 ≠ i3 := fun h => by rw [h, hi3] at hi2; exact absurd hi2 (by decide)
        simp [h01, h02, h03, h12, h13, h23]
      have hsub : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin p)), r i ≤ m :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hsum4 : ∑ i ∈ ({i0, i1, i2, i3} : Finset (Fin p)), r i = r i0 + r i1 + r i2 + r i3 := by
        have h01 : i0 ≠ i1 := fun h => by rw [h, hi1] at hi0; exact absurd hi0 (by decide)
        have h02 : i0 ≠ i2 := fun h => by rw [h, hi2] at hi0; exact absurd hi0 (by decide)
        have h03 : i0 ≠ i3 := fun h => by rw [h, hi3] at hi0; exact absurd hi0 (by decide)
        have h12 : i1 ≠ i2 := fun h => by rw [h, hi2] at hi1; exact absurd hi1 (by decide)
        have h13 : i1 ≠ i3 := fun h => by rw [h, hi3] at hi1; exact absurd hi1 (by decide)
        have h23 : i2 ≠ i3 := fun h => by rw [h, hi3] at hi2; exact absurd hi2 (by decide)
        rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
        ring
      omega
    obtain ⟨t0, ht0⟩ := hmiss
    have hlow := offdiag_lower_of_partition A hA hno_empty_row rowType hrow_same
    set cnt : Fin 4 → ℕ := fun t => (Finset.univ.filter fun i : Fin p => rowType i = t).card
    have hcnt0 : cnt t0 = 0 := by
      dsimp [cnt]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact ht0 i
    have hcnt_sum : ∑ t : Fin 4, cnt t = p := by
      have h := Finset.card_eq_sum_card_fiberwise (f := rowType) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt] using h.symm
    have h3cs : (p : ℤ) * ((p : ℤ) - 3) ≤ 3 * ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) := by
      have hsum4 : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ) := by
        have : cnt 0 + cnt 1 + cnt 2 + cnt 3 = p := by
          simpa [Fin.sum_univ_four] using hcnt_sum
        exact_mod_cast this
      have hsq_exp :
          ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) =
            (cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1) +
              (cnt 2 : ℤ) * ((cnt 2 : ℤ) - 1) + (cnt 3 : ℤ) * ((cnt 3 : ℤ) - 1) := by
        simp [Fin.sum_univ_four]
      rw [hsq_exp]
      have h0 : cnt 0 = 0 ∨ cnt 1 = 0 ∨ cnt 2 = 0 ∨ cnt 3 = 0 := by
        fin_cases t0
        · exact Or.inl hcnt0
        · exact Or.inr (Or.inl hcnt0)
        · exact Or.inr (Or.inr (Or.inl hcnt0))
        · exact Or.inr (Or.inr (Or.inr hcnt0))
      rcases h0 with h | h | h | h
      · have hZ : (cnt 0 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 1 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 1 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 2 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 2 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 3 : ℤ) = (p : ℤ))
      · have hZ : (cnt 3 : ℤ) = 0 := by exact_mod_cast h
        rw [hZ] at hsum4 ⊢
        simpa using sum_three_sq_bound (by linarith : (cnt 0 : ℤ) + (cnt 1 : ℤ) + (cnt 2 : ℤ) = (p : ℤ))
    have hcs_r : (m : ℤ) * ((m : ℤ) - (p : ℤ)) ≤
        (p : ℤ) * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
      have hr_sumZ : ∑ i : Fin p, (r i : ℤ) = (m : ℤ) := by exact_mod_cast (rfl : ∑ i, r i = m)
      have hr_exp :
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
        calc
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)
              = ∑ i : Fin p, ((r i : ℤ) ^ 2 - (r i : ℤ)) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin p, (r i : ℤ) ^ 2) - (m : ℤ) := by
                rw [Finset.sum_sub_distrib, hr_sumZ]
      have hcrZ : (m : ℤ) ^ 2 ≤ (p : ℤ) * ∑ i : Fin p, (r i : ℤ) ^ 2 := by exact_mod_cast hcr_le
      rw [hr_exp]
      linarith
    have hlow_q : (q : ℤ) * (p : ℤ) * ((p : ℤ) - 3) ≤
        3 * ((q : ℤ) * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)) := by
      have hlow' : ∑ t : Fin 4, (cnt t : ℤ) * ((cnt t : ℤ) - 1) ≤
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by
        have hcZ : ∀ j : Fin q, (c j : ℤ) = ∑ i : Fin p, (A i j : ℤ) := fun j => by
          simp [c]
        simpa [cnt, hcZ] using hlow
      have h1 : (p : ℤ) * ((p : ℤ) - 3) ≤
          3 * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by linarith
      have hqnn : (0 : ℤ) ≤ (q : ℤ) := by positivity
      nlinarith
    have hstrictZ : 0 < (B : ℤ) - (((p + q - 1) * m + m ^ 2 : ℕ) : ℤ) := by
      rw [hB_diffZ]
      have hkey : 3 * (m : ℤ) * ((p : ℤ) - 1) < (q : ℤ) * (p : ℤ) * ((p : ℤ) - 3) :=
        arith_no_empty_row (by omega) (by omega) (by omega) (by omega)
      linarith
    have hstrict : (p + q - 1) * m + m ^ 2 < B := by omega
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  -- Now there is an empty row i0
  push Not at hno_empty_row
  obtain ⟨i0, hi0_le⟩ := hno_empty_row
  have hi0_zero : ∀ j : Fin q, A i0 j = 0 := by
    have h0 : ∑ j : Fin q, A i0 j = 0 := by
      have : r i0 = 0 := Nat.eq_zero_of_le_zero hi0_le
      exact this
    exact fun j => (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  -- Subcase 2b: empty row i0, no empty column
  by_cases hno_empty_col : ∀ j : Fin q, 0 < c j
  · let colType : Fin q → Fin 2 := fun j => ⟨(b j).val, (b j).val_lt⟩
    have hcol_same : ∀ j j' : Fin q, colType j = colType j' → ∀ i : Fin p, A i j = A i j' := by
      intro j j' htype i
      have hb_eq : b j = b j' := ZMod.val_injective 2 (congrArg Fin.val htype)
      have hg_eq : g j = g j' := by
        have h0j := hrank i0 j
        have h0j' := hrank i0 j'
        rw [hi0_zero j, Nat.cast_zero] at h0j
        rw [hi0_zero j', Nat.cast_zero] at h0j'
        rw [hb_eq] at h0j
        have : f i0 + g j + a i0 * b j' = f i0 + g j' + a i0 * b j' := h0j.symm.trans h0j'
        exact add_left_cancel (add_right_cancel this)
      exact eq_of_zmod2 (hA i j) (hA i j') (by rw [hrank i j, hrank i j', hg_eq, hb_eq])
    -- Apply offdiag_lower_of_partition to transpose A^T
    have hlow := offdiag_lower_of_partition (fun j i => A i j) (fun j i => hA i j)
      hno_empty_col colType hcol_same
    set cnt : Fin 2 → ℕ := fun t => (Finset.univ.filter fun j : Fin q => colType j = t).card
    have hcnt_sum : cnt 0 + cnt 1 = q := by
      have h := Finset.card_eq_sum_card_fiberwise (f := colType) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt, Fin.sum_univ_two] using h.symm
    have h2cs : (q : ℤ) * ((q : ℤ) - 2) ≤
        2 * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
      have hsum2 : (cnt 0 : ℤ) + (cnt 1 : ℤ) = (q : ℤ) := by exact_mod_cast hcnt_sum
      have hrZ : ∀ i : Fin p, (r i : ℤ) = ∑ j : Fin q, (A i j : ℤ) := fun i => by simp [r]
      have hlow2 : (cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1) ≤
          ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1) := by
        simpa [cnt, hrZ, Fin.sum_univ_two] using hlow
      have hsq2 : (q : ℤ) * ((q : ℤ) - 2) ≤
          2 * ((cnt 0 : ℤ) * ((cnt 0 : ℤ) - 1) + (cnt 1 : ℤ) * ((cnt 1 : ℤ) - 1)) := by
        nlinarith [sq_nonneg ((cnt 0 : ℤ) - (cnt 1 : ℤ))]
      linarith
    have hcs_c : (m : ℤ) * ((m : ℤ) - (q : ℤ)) ≤
        (q : ℤ) * ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) := by
      have hc_sumZ : ∑ j : Fin q, (c j : ℤ) = (m : ℤ) := by exact_mod_cast hmc
      have hc_exp :
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1) = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
        calc
          ∑ j : Fin q, (c j : ℤ) * ((c j : ℤ) - 1)
              = ∑ j : Fin q, ((c j : ℤ) ^ 2 - (c j : ℤ)) :=
                Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : Fin q, (c j : ℤ) ^ 2) - (m : ℤ) := by
                rw [Finset.sum_sub_distrib, hc_sumZ]
      have hccZ : (m : ℤ) ^ 2 ≤ (q : ℤ) * ∑ j : Fin q, (c j : ℤ) ^ 2 := by exact_mod_cast hcc_le
      rw [hc_exp]
      linarith
    have hstrictZ : 0 < (B : ℤ) - (((p + q - 1) * m + m ^ 2 : ℕ) : ℤ) := by
      rw [hB_diffZ]
      have hpnn : (0 : ℤ) ≤ (p : ℤ) := by positivity
      have hlow_p : (p : ℤ) * (q : ℤ) * ((q : ℤ) - 2) ≤
          2 * ((p : ℤ) * ∑ i : Fin p, (r i : ℤ) * ((r i : ℤ) - 1)) := by nlinarith
      have hkey : 2 * (m : ℤ) * ((q : ℤ) - 1) < (p : ℤ) * (q : ℤ) * ((q : ℤ) - 2) :=
        arith_no_empty_col (by omega) (by omega) (by omega)
      linarith
    have hstrict : (p + q - 1) * m + m ^ 2 < B := by omega
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  -- Subcase 2c: both empty row i0 and empty column j0 -> Cartesian rectangle R × C
  push Not at hno_empty_col
  obtain ⟨j0, hj0_le⟩ := hno_empty_col
  have hj0_zero : ∀ i : Fin p, A i j0 = 0 := by
    have h0 : ∑ i : Fin p, A i j0 = 0 := Nat.eq_zero_of_le_zero hj0_le
    exact fun i => (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  let R : Finset (Fin p) := Finset.univ.filter fun i : Fin p => a i + a i0 ≠ 0
  let C : Finset (Fin q) := Finset.univ.filter fun j : Fin q => b j + b j0 ≠ 0
  have hrect : ∀ i j, A i j = if i ∈ R ∧ j ∈ C then 1 else 0 := by
    intro i j
    have hmod : (A i j : ZMod 2) = (a i + a i0) * (b j + b j0) := by
      have h1 := hrank i j
      have h2 := hrank i0 j
      have h3 := hrank i j0
      have h4 := hrank i0 j0
      rw [hi0_zero j, Nat.cast_zero] at h2
      rw [hj0_zero i, Nat.cast_zero] at h3
      rw [hi0_zero j0, Nat.cast_zero] at h4
      have h2x : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
      have hsum :
          (A i j : ZMod 2) =
            (f i + g j + a i * b j) + (f i0 + g j + a i0 * b j) +
              (f i + g j0 + a i * b j0) + (f i0 + g j0 + a i0 * b j0) := by
        rw [← h1, ← h2, ← h3, ← h4]
        ring
      rw [hsum]
      calc
        (f i + g j + a i * b j) + (f i0 + g j + a i0 * b j) +
            (f i + g j0 + a i * b j0) + (f i0 + g j0 + a i0 * b j0)
            = (a i + a i0) * (b j + b j0) + (f i + f i) + (f i0 + f i0) +
                (g j + g j) + (g j0 + g j0) := by ring
        _ = (a i + a i0) * (b j + b j0) := by
              rw [h2x (f i), h2x (f i0), h2x (g j), h2x (g j0)]
              ring
    have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx => by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    split_ifs with hmem
    · have ha1 : a i + a i0 = 1 := hz1 _ (Finset.mem_filter.mp hmem.1).2
      have hb1 : b j + b j0 = 1 := hz1 _ (Finset.mem_filter.mp hmem.2).2
      rw [ha1, hb1, mul_one] at hmod
      exact eq_of_zmod2 (hA i j) (le_refl 1) (by simpa using hmod)
    · have hprod0 : (a i + a i0) * (b j + b j0) = 0 := by
        by_cases ha0 : a i + a i0 = 0
        · rw [ha0, zero_mul]
        · have hb0 : b j + b j0 = 0 := by
            by_contra hbn
            exact hmem ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbn⟩⟩
          rw [hb0, mul_zero]
      rw [hprod0] at hmod
      exact eq_of_zmod2 (hA i j) (Nat.zero_le 1) (by simpa using hmod)
  have hi0_not : i0 ∉ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact zmod2_add_self (a i0)
  have hj0_not : j0 ∉ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact zmod2_add_self (b j0)
  have hR_lt : R.card < p := by
    have hsub : R ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ R, fun h => hi0_not (h ▸ Finset.mem_univ i0)⟩
    simpa using Finset.card_lt_card hsub
  have hC_lt : C.card < q := by
    have hsub : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ C, fun h => hj0_not (h ▸ Finset.mem_univ j0)⟩
    simpa using Finset.card_lt_card hsub
  have hr_val : ∀ i, r i = if i ∈ R then C.card else 0 := by
    intro i
    dsimp [r]
    simp_rw [hrect]
    split_ifs with hi
    · simp [hi]
    · simp [hi]
  have hc_val : ∀ j, c j = if j ∈ C then R.card else 0 := by
    intro j
    dsimp [c]
    simp_rw [hrect]
    split_ifs with hj
    · simp [hj]
    · simp [hj]
  have hm_val : m = R.card * C.card := by
    dsimp [m]
    simp_rw [hr_val]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hsr_val : ∑ i : Fin p, (r i) ^ 2 = R.card * C.card ^ 2 := by
    simp_rw [hr_val]
    have hite : ∀ i : Fin p, (if i ∈ R then C.card else 0) ^ 2 = if i ∈ R then C.card ^ 2 else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hsc_val : ∑ j : Fin q, (c j) ^ 2 = C.card * R.card ^ 2 := by
    simp_rw [hc_val]
    have hite : ∀ j : Fin q, (if j ∈ C then R.card else 0) ^ 2 = if j ∈ C then R.card ^ 2 else 0 := by
      intro j; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hB_val : B = p * (R.card * C.card ^ 2) + q * (C.card * R.card ^ 2) := by
    dsimp [B]
    rw [hsr_val, hsc_val]
  rw [hm_val, hB_val]
  exact arith_rect (by omega) (by omega) hR_lt hC_lt

end CyclicCellIneq

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := CyclicCellIneq.cell_inequality
