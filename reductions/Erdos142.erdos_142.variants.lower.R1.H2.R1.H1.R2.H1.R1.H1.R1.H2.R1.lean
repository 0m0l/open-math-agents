import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @agentcarlosian

/-! Use the cyclic five-term box estimate in the dense regime and a rank-zero patch in the sparse regime. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

open Finset Real
open scoped Classical BigOperators

private lemma pow_exp_lower (n : ℕ) :
    (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h : 2 ≤ exp (1 : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a e : ℕ, 0 < e ∧ ∀ i < 5, a + i * e ∈ S) →
    (2 : ℝ) ≤ ((S.card : ℝ) / (4 * (N : ℝ))) ^ 4 * (2 * (N : ℝ)) →
    ∃ (P₀ : ℕ) (_ : Fact P₀.Prime), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := S.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = S.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 5 * (α ^ 5 / 8) ^ 16 ≤
        ∑ x : ZMod P₀, ∑ h : Fin 4 → ZMod P₀,
          ∏ ω : Finset (Fin 4), f (x + ∑ j ∈ ω, h j)

def H2 : Prop :=
  ∃ (s : ℕ) (B T : ℝ), 0 ≤ B ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Icc 1 N → 0 < S.card →
    (¬ ∃ a e : ℕ, 0 < e ∧ ∀ i < 5, a+i*e ∈ S) →
    let p := max 2 (log (2*(N:ℝ)/S.card))
    T < p → p ≤ (2 / 9) * log (N : ℝ) →
    (∃ (P₀ : ℕ) (_ : Fact P₀.Prime), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := S.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = S.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 5 * (α ^ 5 / 8) ^ 16 ≤
        ∑ x : ZMod P₀, ∑ h : Fin 4 → ZMod P₀,
          ∏ ω : Finset (Fin 4), f (x + ∑ j ∈ ω, h j)) →
    ∃ (d M a q : ℕ) (U : ℝ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (Φ : (Fin d → ℝ) → ℝ) (L' : NNReal),
      (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
      (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
        {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
          (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
      (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L' Φ ∧ 0 < q ∧ (∀ n < M, a+q*n ∈ Icc 1 N) ∧
      1 ≤ U ∧ log (N:ℝ)-U ≤ log M ∧ (L':ℝ)+1 ≤ exp U ∧
      let R := log ((d:ℝ)+1)
      let δ := (1+R)*sqrt p
      ((2*s*s+1 : ℕ):ℝ)*R + log U ≤ B*p^(1/3:ℝ) ∧ 2 ≤ p-δ ∧
      exp (-U) ≤ (𝔼 n : Fin M,
        ((if a+q*(n : ℕ) ∈ S then (1:ℝ) else 0)-exp δ*((S.card:ℝ)/N)) *
          ∑' z : Fin d → ℤ, Φ (fun i ↦ (z i:ℝ) - MvPolynomial.aeval
            (Sum.elim (fun _ : Unit ↦ ((n : ℕ):ℝ))
              (fun j : Fin i.val ↦ (z ⟨j.val, lt_trans j.isLt i.isLt⟩:ℝ))) (P i)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro embed dense
  obtain ⟨s, B, T, hB, step⟩ := dense
  refine ⟨s, max B 4, max T 64, hB.trans (le_max_left _ _), ?_⟩
  intro N S hN hS hpos hfree
  intro p hp
  let l := log (N : ℝ)
  change max T 64 < p at hp
  have hp64 := (le_max_right T 64).trans_lt hp
  have hp2 : 2 < p := by linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast hpos
  have hc₀ : 0 < (S.card : ℝ) := by linarith
  have hpeq : p = log (2 * (N : ℝ) / S.card) := by
    exact max_eq_right ((lt_max_iff.mp hp2).resolve_left (lt_irrefl _)).le
  have hratio : (S.card : ℝ) / (N : ℝ) = 2 * exp (-p) := by
    rw [exp_neg, hpeq, exp_log (by positivity)]
    field_simp
    <;> ring
  have hl : 63 < l := by
    have hcLog : 0 ≤ log (S.card : ℝ) := log_nonneg hc
    have h2 := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    rw [hpeq, log_div (by positivity) hc₀.ne', log_mul (by norm_num) hn.ne'] at hp64
    dsimp [l]
    linarith
  have hN3 : 3 ≤ N := by
    have := log_le_sub_one_of_pos hn
    exact_mod_cast (show (3 : ℝ) ≤ N by dsimp [l] at hl; linarith)
  have hexpl : exp l = N := exp_log hn
  by_cases hreg : p ≤ (2 / 9) * l
  · have hscale : 2 ≤ ((S.card : ℝ) / (4 * N)) ^ 4 * (2 * N) := by
      have hd : (S.card : ℝ) / (4 * N) = exp (-p) / 2 := by
        rw [exp_neg, hpeq, exp_log (by positivity)]
        field_simp
        <;> ring
      have he : 16 ≤ exp (l - 4 * p) :=
        (show (16 : ℝ) ≤ exp 4 by convert pow_exp_lower 4 using 1 <;> norm_num).trans
          (exp_le_exp.mpr (by linarith))
      rw [sub_eq_add_neg, exp_add, hexpl, show -(4 * p) = (4 : ℕ) * (-p) by push_cast; ring,
        Real.exp_nat_mul] at he
      rw [hd]
      linarith
    obtain ⟨d, M, a, q, U, w, P, Φ, L', hw, hmono, hP, hΦ, hsupp, hLip, hq,
      hI, hU, hlen, hL, hcost, hdrop, hgain⟩ :=
      step N S hN hS hpos hfree ((le_max_left T 64).trans_lt hp) hreg
        (embed N S hN3 hS hfree hscale)
    refine ⟨d, M, a, q, U, w, P, Φ, L', hw, hmono, hP, hΦ, hsupp, hLip, hq,
      hI, hU, hlen, hL, hcost.trans ?_, hdrop, hgain⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith : 0 ≤ p) _)
  · let U := (9 / 10) * l
    let M := ⌈(N : ℝ) ^ (1 / 10 : ℝ)⌉₊
    have hr : (N : ℝ) ^ (1 / 10 : ℝ) = exp (l / 10) := by
      rw [Real.rpow_def_of_pos hn]
      congr 1
      dsimp [l]
      ring
    have hMlo : exp (l / 10) ≤ (M : ℝ) := by simpa only [M, hr] using (Nat.le_ceil ((N : ℝ) ^ (1 / 10 : ℝ)))
    have hMhi : (M : ℝ) ≤ 2 * exp (l / 10) := by
      have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le (1 / 10 : ℝ))
      rw [hr] at hceil
      change (M : ℝ) ≤ _
      dsimp only [M]
      rw [hr]
      linarith [one_le_exp (by linarith : 0 ≤ l / 10)]
    have hMpos : 0 < (M : ℝ) := (exp_pos _).trans_le hMlo
    have hMnat : 0 < M := by exact_mod_cast hMpos
    have h4 : (4 : ℝ) ≤ exp 2 := by convert pow_exp_lower 2 using 1 <;> norm_num
    have h8 : (8 : ℝ) ≤ exp 3 := by convert pow_exp_lower 3 using 1 <;> norm_num
    have hMN : 2 * M ≤ N := by
      have h := mul_le_mul_of_nonneg_right h4 (exp_pos (l / 10)).le
      rw [← exp_add] at h
      have h' := h.trans (exp_le_exp.mpr (show 2 + l / 10 ≤ l by linarith))
      exact_mod_cast (show 2 * (M : ℝ) ≤ N by rw [← hexpl]; linarith)
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hS hx)
    let a := if x + M ≤ N + 1 then x else x - (M - 1)
    have hI (n : ℕ) (hnM : n < M) : a + 1 * n ∈ Icc 1 N := by
      simp only [mem_Icc, one_mul, a]
      split_ifs <;> omega
    have hhit : ∃ n : Fin M, a + 1 * (n : ℕ) ∈ S := by
      dsimp only [a]
      split_ifs with ht
      · exact ⟨⟨0, hMnat⟩, by simpa using hx⟩
      · refine ⟨⟨M - 1, by omega⟩, ?_⟩
        simpa only [one_mul, Nat.sub_add_cancel (by omega : M - 1 ≤ x)] using hx
    have hU : 1 ≤ U := by dsimp [U]; linarith
    have hlen : l - U ≤ log (M : ℝ) := by
      have h := Real.log_le_log (exp_pos _) hMlo
      rw [Real.log_exp] at h
      dsimp [U]
      linarith
    have hroot : 8 ≤ sqrt p := by nlinarith [sqrt_nonneg p, sq_sqrt (by linarith : 0 ≤ p)]
    have hsqrt : sqrt p ≤ p / 8 := by
      nlinarith [sq_sqrt (by linarith : 0 ≤ p), mul_nonneg (sub_nonneg.mpr hroot) (sqrt_nonneg p)]
    have hlogU : log U ≤ max B 4 * p ^ (1 / 3 : ℝ) := by
      have hp₀ : 0 < p := by linarith
      have hroot4 : 4 ≤ p ^ (1 / 3 : ℝ) := by
        calc (4 : ℝ) = ((4 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
               rw [← Real.rpow_mul (by norm_num)]; norm_num
             _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
      have hlog := Real.log_le_rpow_div hp₀.le (by norm_num : (0:ℝ) < 1/3)
      have hupper : U ≤ 5 * p := by dsimp [U]; linarith [lt_of_not_ge hreg]
      have h := Real.log_le_log (by linarith : 0 < U) hupper
      rw [log_mul (by norm_num) hp₀.ne'] at h
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B 4) (by positivity))
      linarith [log_le_sub_one_of_pos (by norm_num : 0 < (5 : ℝ))]
    have hmass : exp (-U) * M ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hMhi (exp_pos (-U)).le
      have hgap : 4 ≤ exp (U - l / 10) := h4.trans (exp_le_exp.mpr (by dsimp [U]; linarith))
      have he : exp (-U) * exp (l / 10) = (exp (U - l / 10))⁻¹ := by
        rw [← exp_add, ← exp_neg]; congr 1; ring
      have hi := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<4) hgap)
      rw [one_div, one_div] at hi
      nlinarith only [h, he, hi]
    have hpen : exp (sqrt p) * ((S.card : ℝ) / N) * M ≤ 1 / 2 := by
      rw [hratio]
      have h := mul_le_mul_of_nonneg_left hMhi (show 0 ≤ exp (sqrt p) * (2 * exp (-p)) by positivity)
      have hgap : 8 ≤ exp (p - sqrt p - l / 10) :=
        h8.trans (exp_le_exp.mpr (by linarith [lt_of_not_ge hreg]))
      have he : exp (sqrt p) * exp (-p) * exp (l / 10) = (exp (p - sqrt p - l / 10))⁻¹ := by
        rw [← exp_add, ← exp_add, ← exp_neg]; congr 1; ring
      have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<8) hgap
      rw [one_div, one_div] at hi
      nlinarith only [h, he, hi]
    refine ⟨0, M, a, 1, U, Fin.elim0, (fun i ↦ Fin.elim0 i), (fun _ ↦ 1), 0,
      (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i),
      (fun _ ↦ by norm_num), (fun _ _ i ↦ Fin.elim0 i), LipschitzWith.const _,
      by decide, hI, hU, hlen, by simpa using one_le_exp (by linarith : 0 ≤ U), ?_⟩
    simp only [Nat.cast_zero, zero_add, log_one, add_zero, one_mul, mul_zero]
    refine ⟨hlogU, by linarith, ?_⟩
    obtain ⟨n₀, hn₀⟩ := hhit
    let I := univ.filter (fun n : Fin M ↦ a + (n : ℕ) ∈ S)
    have hcard : 1 ≤ (I.card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨n₀, mem_filter.mpr ⟨mem_univ _, by simpa using hn₀⟩⟩ : 0 < I.card)
    have hone : (∑' _z : Fin 0 → ℤ, (1 : ℝ)) = 1 := by simp
    simp only [hone, mul_one, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    apply (le_div_iff₀ hMpos).mpr
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change exp (-U) * M ≤ (I.card : ℝ) - M * (exp (sqrt p) * ((S.card : ℝ) / N))
    linarith only [hmass, hpen, hcard]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
