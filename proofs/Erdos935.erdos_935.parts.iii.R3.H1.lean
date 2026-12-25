import OMAReductions.R_Erdos935_erdos_935_parts_iii_R3
import Mathlib

/-!
# Erdős 935 (iii): blocks with a squarefree member

Credit: @bigdegenenergy.
-/

open Filter
open scoped BigOperators

private theorem interval_prime_unique {n ℓ a b p : ℕ}
    (ha : a ∈ Finset.Icc n (n + ℓ)) (hb : b ∈ Finset.Icc n (n + ℓ))
    (hp : ℓ < p) (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  rcases le_total a b with hab | hba
  · have hd := Nat.dvd_sub hpb hpa
    by_contra h
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  · have hd := Nat.dvd_sub hpa hpb
    by_contra h
    have hpos : 0 < a - b := by omega
    have := Nat.le_of_dvd hpos hd
    omega

private theorem squarefree_block_bound {n ℓ m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Finset.Icc n (n + ℓ)) (hsq : Squarefree m) :
    m * Erdos367.B 2 (∏ a ∈ Finset.Icc n (n + ℓ), a) ≤
      (ℓ + 1) ^ (ℓ + 1) * (∏ a ∈ Finset.Icc n (n + ℓ), a) := by
  let s := Finset.Icc n (n + ℓ)
  let P := ∏ a ∈ s, a
  let R := ∏ a ∈ s.erase m, a
  have hnz (a : ℕ) (ha : a ∈ s) : a ≠ 0 := by
    have := (Finset.mem_Icc.mp ha).1
    omega
  have hmz := hnz m hm
  have hR : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    hnz a (Finset.mem_of_mem_erase ha)
  have hP : m * R = P := Finset.mul_prod_erase s id hm
  have hPz : P ≠ 0 := hP ▸ mul_ne_zero hmz hR
  let S := m.factorization.support.filter (fun p => p ≤ ℓ)
  let L := m.factorization.support.filter (fun p => ¬ p ≤ ℓ)
  let C := P.factorization.support.filter (fun p => ¬ 2 ≤ P.factorization p)
  have hms : (∏ p ∈ S, p ^ m.factorization p) * (∏ p ∈ L, p ^ m.factorization p) = m := by
    rw [show (∏ p ∈ S, p ^ m.factorization p) * (∏ p ∈ L, p ^ m.factorization p) =
      ∏ p ∈ m.factorization.support, p ^ m.factorization p from
      Finset.prod_filter_mul_prod_filter_not _ _ _]
    exact Nat.prod_factorization_pow_eq_self hmz
  have hPC : Erdos367.B 2 P * (∏ p ∈ C, p ^ P.factorization p) = P := by
    unfold Erdos367.B
    rw [show (∏ p ∈ P.factorization.support with 2 ≤ P.factorization p, p ^ P.factorization p) *
      (∏ p ∈ C, p ^ P.factorization p) = ∏ p ∈ P.factorization.support, p ^ P.factorization p from
      Finset.prod_filter_mul_prod_filter_not _ _ _]
    exact Nat.prod_factorization_pow_eq_self hPz
  have hL (p : ℕ) (hp : p ∈ L) : p ∈ C ∧ m.factorization p = P.factorization p := by
    have hs := (Finset.mem_filter.mp hp).1
    have hl : ℓ < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hfac : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [Nat.support_factorization] at hs
    obtain ⟨hq, hpm⟩ := (Nat.mem_primeFactors_of_ne_zero hmz).mp hs
    have hpr : ¬ p ∣ R := by
      intro hd
      obtain ⟨a, ha, hpa⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
      exact (Finset.mem_erase.mp ha).1
        (interval_prime_unique (Finset.mem_of_mem_erase ha) hm hl hpa hpm)
    have hr0 : R.factorization p = 0 := by
      by_contra hr
      exact hpr ((hq.dvd_iff_one_le_factorization hR).mpr (by omega))
    have heq : P.factorization p = m.factorization p := by
      rw [← hP, Nat.factorization_mul hmz hR, Finsupp.add_apply, hr0, add_zero]
    exact ⟨Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (heq.symm ▸ hfac),
      by rw [heq]; have := hsq.natFactorization_le_one p; omega⟩, heq.symm⟩
  have hlarge : (∏ p ∈ L, p ^ m.factorization p) ≤ ∏ p ∈ C, p ^ P.factorization p := by
    calc
      _ = ∏ p ∈ L, p ^ P.factorization p := Finset.prod_congr rfl fun p hp => by rw [(hL p hp).2]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => (hL p hp).1)
        (fun p hp _ => by
          have hs := (Finset.mem_filter.mp hp).1
          rw [Nat.support_factorization] at hs
          exact Nat.one_le_pow _ _ ((Nat.mem_primeFactors_of_ne_zero hPz).mp hs).1.pos)
  have hsmall : (∏ p ∈ S, p ^ m.factorization p) ≤ (ℓ + 1) ^ (ℓ + 1) := by
    have hS : S ⊆ Finset.range (ℓ + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    calc
      _ ≤ ∏ _p ∈ S, (ℓ + 1) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpos : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1
        have hle := hsq.natFactorization_le_one p
        have he : m.factorization p = 1 := by omega
        rw [he, pow_one]
        exact Nat.le_succ_of_le (Finset.mem_filter.mp hp).2
      _ ≤ ∏ _p ∈ Finset.range (ℓ + 1), (ℓ + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le' (f := fun _ => ℓ + 1) hS
          (fun _ _ _ => Nat.succ_pos ℓ)
      _ = _ := by simp
  change m * Erdos367.B 2 P ≤ (ℓ + 1) ^ (ℓ + 1) * P
  calc
    _ = ((∏ p ∈ S, p ^ m.factorization p) * (∏ p ∈ L, p ^ m.factorization p)) * Erdos367.B 2 P := by rw [hms]
    _ ≤ ((ℓ + 1) ^ (ℓ + 1) * (∏ p ∈ C, p ^ P.factorization p)) * Erdos367.B 2 P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsmall hlarge)
    _ = _ := by rw [mul_assoc, mul_comm (∏ p ∈ C, p ^ P.factorization p), hPC]

private theorem squarefree_ratio_bound {n ℓ m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Finset.Icc n (n + ℓ)) (hsq : Squarefree m) :
    (Erdos367.B 2 (∏ a ∈ Finset.Icc n (n + ℓ), a) : ℝ) / (n : ℝ) ^ (ℓ + 1) ≤
      (((ℓ : ℝ) + 1) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ (ℓ + 1)) / (n : ℝ) := by
  let s := Finset.Icc n (n + ℓ)
  let P := ∏ a ∈ s, a
  let B := Erdos367.B 2 P
  let K : ℝ := ((ℓ : ℝ) + 1) ^ (ℓ + 1)
  have hB : (n : ℝ) * (B : ℝ) ≤ K * (P : ℝ) := by
    have h : n * B ≤ (ℓ + 1) ^ (ℓ + 1) * P :=
      (Nat.mul_le_mul_right B (Finset.mem_Icc.mp hm).1).trans (squarefree_block_bound hn hm hsq)
    dsimp [K]
    exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  have hc : (n : ℝ) + (ℓ : ℝ) ≤ (n : ℝ) * ((ℓ : ℝ) + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hℓ0]
  have hcard : s.card = ℓ + 1 := by
    dsimp [s]
    rw [Nat.card_Icc]
    omega
  have hprod : (P : ℝ) ≤ (n : ℝ) ^ (ℓ + 1) * K := by
    calc
      (P : ℝ) = ∏ a ∈ s, (a : ℝ) := by simp [P]
      _ ≤ ∏ _a ∈ s, (n : ℝ) * ((ℓ : ℝ) + 1) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro a ha
          have h : a ≤ n + ℓ := (Finset.mem_Icc.mp ha).2
          exact (by exact_mod_cast h : (a : ℝ) ≤ (n : ℝ) + (ℓ : ℝ)).trans hc
      _ = _ := by simp [hcard, mul_pow, K]
  change (B : ℝ) / (n : ℝ) ^ (ℓ + 1) ≤ (K * K) / (n : ℝ)
  apply (div_le_div_iff₀ (pow_pos hn0 _) hn0).2
  calc
    _ = (n : ℝ) * (B : ℝ) := mul_comm _ _
    _ ≤ K * (P : ℝ) := hB
    _ ≤ K * ((n : ℝ) ^ (ℓ + 1) * K) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R3.H1 := by
  intro ℓ _ ε hε
  have hlim := tendsto_const_div_atTop_nhds_zero_nat
    (((ℓ : ℝ) + 1) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ (ℓ + 1))
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hbound hm
  obtain ⟨m, hm, hsq⟩ := hm
  exact (squarefree_ratio_bound hn hm hsq).trans_lt hbound
