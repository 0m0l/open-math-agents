import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up75045

open Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R2.H1 := by
  intro L D hD
  let B : ℕ := 2 * D
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  let A : ℕ := 2 * D * (B + 1) ^ (L + 1)
  refine ⟨A, ?_⟩
  intro n hn W hW
  obtain ⟨hn_pos, hprod_eq⟩ := R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne'] at hprod_eq
  -- Define Q(p) for p ∈ W
  let Q : ℕ → Finset ℕ := fun p =>
    ((p + 1).primeFactors.erase 2).filter (fun q => n.factorization q ≤ q ^ L)
  have hQ_card : ∀ p ∈ W, L + 2 ≤ (Q p).card := fun p hp => (hW p hp).2.2.2
  have hQ_ne : ∀ p ∈ W, (Q p).Nonempty := fun p hp =>
    Finset.card_pos.mp (by have := hQ_card p hp; omega)
  let qmin : ℕ → ℕ := fun p => if h : (Q p).Nonempty then (Q p).min' h else 0
  have hqmin_mem : ∀ p ∈ W, qmin p ∈ Q p := by
    intro p hp
    dsimp only [qmin]; rw [dif_pos (hQ_ne p hp)]
    exact Finset.min'_mem _ _
  have hqmin_le : ∀ p ∈ W, ∀ q ∈ Q p, qmin p ≤ q := by
    intro p hp q hq
    dsimp only [qmin]; rw [dif_pos (hQ_ne p hp)]
    exact Finset.min'_le _ q hq
  -- Key bound 1: For every p ∈ W, (qmin p) ^ (L + 2) ≤ p + 1
  have hqmin_pow_le : ∀ p ∈ W, (qmin p) ^ (L + 2) ≤ p + 1 := by
    intro p hp
    have hq_pos : 1 ≤ qmin p := by
      have hm := hqmin_mem p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)
      exact hpr.pos
    have hdvd_prod : (∏ q ∈ Q p, q) ∣ p + 1 :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q)
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))).trans (Nat.prod_primeFactors_dvd _)
    have hle1 : (qmin p) ^ (L + 2) ≤ (qmin p) ^ (Q p).card :=
      Nat.pow_le_pow_right hq_pos (hQ_card p hp)
    have hle2 : (qmin p) ^ (Q p).card ≤ ∏ q ∈ Q p, q := by
      calc (qmin p) ^ (Q p).card = ∏ _q ∈ Q p, qmin p := by simp
        _ ≤ ∏ q ∈ Q p, q := Finset.prod_le_prod' fun q hq => hqmin_le p hp q hq
    have hle3 : ∏ q ∈ Q p, q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd_prod
    exact hle1.trans (hle2.trans hle3)
  -- Key bound 2: For every q, the fiber F(q) = {p ∈ W | qmin p = q} has card ≤ q ^ L
  have hfib_card : ∀ q : ℕ, (W.filter (fun p => qmin p = q)).card ≤ q ^ L := by
    intro q
    let F := W.filter (fun p => qmin p = q)
    by_cases hF : F.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hF
      rcases Finset.mem_filter.mp hp₀ with ⟨hp₀W, hqp₀⟩
      have hq_in : q ∈ Q p₀ := hqp₀ ▸ hqmin_mem p₀ hp₀W
      have hq_er : q ∈ (p₀ + 1).primeFactors.erase 2 := (Finset.mem_filter.mp hq_in).1
      have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_er).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_er).2
      have hq_fac_le : n.factorization q ≤ q ^ L := (Finset.mem_filter.mp hq_in).2
      -- ∏ p ∈ F, (p + 1) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n
      have hF_sub : F ⊆ n.primeFactors := fun p hp => (hW p (Finset.mem_filter.mp hp).1).1
      have hprod_dvd : (∏ p ∈ F, (p + 1)) ∣ 2 * n := by
        rw [← hprod_eq]
        have heq_f : ∏ p ∈ F, (p + 1) = ∏ p ∈ F, (1 + p ^ n.factorization p) := by
          apply Finset.prod_congr rfl; intro p hp
          have h1 := (hW p (Finset.mem_filter.mp hp).1).2.1
          rw [h1, pow_one, add_comm]
        rw [heq_f]
        exact Finset.prod_dvd_prod_of_subset F n.primeFactors _ hF_sub
      have hq_pow_dvd : q ^ F.card ∣ ∏ p ∈ F, (p + 1) := by
        have h1 : q ^ F.card = ∏ _p ∈ F, q := by simp
        rw [h1]
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hqp⟩
        have hqm : q ∈ Q p := hqp ▸ hqmin_mem p hpW
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqm).1)
      have hq_dvd_2n : q ^ F.card ∣ 2 * n := dvd_trans hq_pow_dvd hprod_dvd
      have hle_fac : F.card ≤ (2 * n).factorization q := by
        have h2n_ne : 2 * n ≠ 0 := by omega
        exact (hq_pr.pow_dvd_iff_le_factorization h2n_ne).mp hq_dvd_2n
      have h2_fac : (2 * n).factorization q = n.factorization q := by
        rw [Nat.factorization_mul two_ne_zero hn_pos.ne', Finsupp.add_apply]
        have h20 : (2 : ℕ).factorization q = 0 := by
          rw [Nat.factorization_eq_zero_of_not_dvd]
          intro hd
          exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hd)
        omega
      change F.card ≤ q ^ L
      omega
    · change F.card ≤ q ^ L
      rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
  -- Split W into W_lo (qmin p ≤ B) and W_hi (B < qmin p)
  let W_lo := W.filter (fun p => qmin p ≤ B)
  let W_hi := W.filter (fun p => ¬ qmin p ≤ B)
  have hsplit_sum :
      ∑ p ∈ W, (1 : ℝ) / ((p : ℝ) + 1) =
        (∑ p ∈ W_lo, (1 : ℝ) / ((p : ℝ) + 1)) + ∑ p ∈ W_hi, (1 : ℝ) / ((p : ℝ) + 1) := by
    exact (Finset.sum_filter_add_sum_filter_not W (fun p => qmin p ≤ B) _).symm
  rw [hsplit_sum]
  -- Bound 1: W_lo sum ≤ 1 / (2 * D)
  have hlo_card : W_lo.card ≤ (B + 1) ^ (L + 1) := by
    have hsub : W_lo ⊆ (Finset.range (B + 1)).biUnion (fun q => W.filter (fun p => qmin p = q)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpW, hleB⟩
      exact Finset.mem_biUnion.mpr ⟨qmin p, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hpW, rfl⟩⟩
    calc W_lo.card
        ≤ ∑ q ∈ Finset.range (B + 1), (W.filter (fun p => qmin p = q)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Finset.range (B + 1), q ^ L := Finset.sum_le_sum fun q _ => hfib_card q
      _ ≤ ∑ _q ∈ Finset.range (B + 1), (B + 1) ^ L :=
          Finset.sum_le_sum fun q hq => Nat.pow_le_pow_left (by have := Finset.mem_range.mp hq; omega) L
      _ = (B + 1) * (B + 1) ^ L := by simp
      _ = (B + 1) ^ (L + 1) := (pow_succ' (B + 1) L).symm
  have hlo_sum : ∑ p ∈ W_lo, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 / (2 * (D : ℝ)) := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by
      dsimp only [A]
      have : 0 < 2 * D * (B + 1) ^ (L + 1) := by positivity
      exact_mod_cast this
    calc ∑ p ∈ W_lo, (1 : ℝ) / ((p : ℝ) + 1)
        ≤ ∑ _p ∈ W_lo, (1 : ℝ) / (A : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          have hAp : A < p := (hW p (Finset.mem_filter.mp hp).1).2.2.1
          apply one_div_le_one_div_of_le hA_pos
          have : (A : ℝ) < (p : ℝ) := by exact_mod_cast hAp
          linarith
      _ = (W_lo.card : ℝ) / (A : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ (((B + 1) ^ (L + 1) : ℕ) : ℝ) / (A : ℝ) := by
          apply div_le_div_of_nonneg_right (by exact_mod_cast hlo_card) hA_pos.le
      _ = 1 / (2 * (D : ℝ)) := by
          dsimp only [A]
          have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          have hpow_ne : (((B + 1) ^ (L + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hD_pos.ne', hpow_ne]
  -- Bound 2: W_hi sum ≤ 1 / (2 * D)
  let R : ℕ := max B (W_hi.sup qmin)
  have hhi_sum : ∑ p ∈ W_hi, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 / (2 * (D : ℝ)) := by
    have hpart : ∑ p ∈ W_hi, (1 : ℝ) / ((p : ℝ) + 1) =
        ∑ q ∈ Finset.Icc (B + 1) R, ∑ p ∈ W_hi.filter (fun p => qmin p = q),
          (1 : ℝ) / ((p : ℝ) + 1) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro p hp
      have hgt : B < qmin p := by have := (Finset.mem_filter.mp hp).2; omega
      have hle : qmin p ≤ R := le_trans (Finset.le_sup hp) (le_max_right B _)
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    rw [hpart]
    calc ∑ q ∈ Finset.Icc (B + 1) R, ∑ p ∈ W_hi.filter (fun p => qmin p = q),
            (1 : ℝ) / ((p : ℝ) + 1)
        ≤ ∑ q ∈ Finset.Icc (B + 1) R, (1 : ℝ) / (q : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := by
            have : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
            exact_mod_cast (show 0 < q by omega)
          have hsub_fib : W_hi.filter (fun p => qmin p = q) ⊆ W.filter (fun p => qmin p = q) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          have hcard_q : (W_hi.filter (fun p => qmin p = q)).card ≤ q ^ L :=
            (Finset.card_le_card hsub_fib).trans (hfib_card q)
          calc ∑ p ∈ W_hi.filter (fun p => qmin p = q), (1 : ℝ) / ((p : ℝ) + 1)
              ≤ ∑ _p ∈ W_hi.filter (fun p => qmin p = q), (1 : ℝ) / (q : ℝ) ^ (L + 2) := by
                apply Finset.sum_le_sum; intro p hp
                have hpW : p ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
                have hqp : qmin p = q := (Finset.mem_filter.mp hp).2
                have hpow_nat : q ^ (L + 2) ≤ p + 1 := hqp ▸ hqmin_pow_le p hpW
                apply one_div_le_one_div_of_le (by positivity)
                exact_mod_cast hpow_nat
            _ = ((W_hi.filter (fun p => qmin p = q)).card : ℝ) / (q : ℝ) ^ (L + 2) := by
                simp [div_eq_mul_inv]
            _ ≤ ((q ^ L : ℕ) : ℝ) / (q : ℝ) ^ (L + 2) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcard_q) (by positivity)
            _ = (1 : ℝ) / (q : ℝ) ^ 2 := by
                push_cast
                rw [pow_add]
                field_simp [hq_pos.ne']
      _ ≤ 1 / (B : ℝ) - 1 / (R : ℝ) := by
          simpa only [one_div, Finset.Icc_add_one_left_eq_Ioc] using
            sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) (le_max_left B _)
      _ ≤ 1 / (B : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
          linarith
      _ = 1 / (2 * (D : ℝ)) := by dsimp only [B]; push_cast; rfl
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hhalf : (1 : ℝ) / (2 * (D : ℝ)) + 1 / (2 * (D : ℝ)) = 1 / (D : ℝ) := by
    field_simp [hD_pos.ne']; ring
  linarith

end OMA.Proof_Erdos1052_Up75045

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up75045.solution_aux
