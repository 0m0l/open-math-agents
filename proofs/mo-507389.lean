import OMAStatements.S_mo_507389

open Finset

namespace OMA.S_mo_507389.Proof

/-! ## Step 1: Exponent sequence and dyadic prime reciprocal bound -/

private def aSeq : ℕ → ℕ
  | 0 => 200
  | n + 1 => aSeq n + aSeq n / 40

private lemma aSeq_ge (n : ℕ) : 200 ≤ aSeq n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp [aSeq]; omega

private lemma aSeq_lt (n : ℕ) : aSeq n < aSeq (n + 1) := by
  have h := aSeq_ge n
  simp [aSeq]
  omega

private lemma aSeq_strictMono : StrictMono aSeq :=
  strictMono_nat_of_lt_succ aSeq_lt

private lemma aSeq_step_le (n : ℕ) : 40 * (aSeq (n + 1) - aSeq n) ≤ aSeq n := by
  simp [aSeq]
  omega

private lemma aSeq_growth (n : ℕ) : 81 * aSeq n ≤ 80 * aSeq (n + 1) := by
  have h := aSeq_ge n
  simp [aSeq]
  omega

private lemma aSeq_pow_le (u m : ℕ) :
    (81 : ℝ) ^ m * (aSeq u : ℝ) ≤ (80 : ℝ) ^ m * (aSeq (u + m) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (81 : ℝ) * (aSeq (u + m) : ℝ) ≤ (80 : ℝ) * (aSeq (u + (m + 1)) : ℝ) := by
      exact_mod_cast aSeq_growth (u + m)
    calc
      (81 : ℝ) ^ (m + 1) * (aSeq u : ℝ)
        = (81 : ℝ) * ((81 : ℝ) ^ m * (aSeq u : ℝ)) := by ring
      _ ≤ (81 : ℝ) * ((80 : ℝ) ^ m * (aSeq (u + m) : ℝ)) := by gcongr
      _ = (80 : ℝ) ^ m * ((81 : ℝ) * (aSeq (u + m) : ℝ)) := by ring
      _ ≤ (80 : ℝ) ^ m * ((80 : ℝ) * (aSeq (u + (m + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (80 : ℝ) ^ (m + 1) * (aSeq (u + (m + 1)) : ℝ) := by ring

private lemma aSeq_sum_le (R : ℕ) :
    ∑ u ∈ range R, aSeq u ≤ 81 * aSeq R := by
  have hR : (∑ u ∈ range R, (aSeq u : ℝ)) ≤ 81 * (aSeq R : ℝ) := by
    have hterm : ∀ u ∈ range R, (aSeq u : ℝ) ≤ (80 / 81 : ℝ) ^ (R - u) * (aSeq R : ℝ) := by
      intro u hu
      rw [mem_range] at hu
      have hpow := aSeq_pow_le u (R - u)
      rw [Nat.add_sub_cancel' hu.le] at hpow
      have h81 : (0 : ℝ) < (81 : ℝ) ^ (R - u) := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h81]
      linarith
    calc
      ∑ u ∈ range R, (aSeq u : ℝ)
        ≤ ∑ u ∈ range R, (80 / 81 : ℝ) ^ (R - u) * (aSeq R : ℝ) := sum_le_sum hterm
      _ = (aSeq R : ℝ) * ∑ u ∈ range R, (80 / 81 : ℝ) ^ (R - u) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ (aSeq R : ℝ) * 81 := by
          gcongr
          have h1 : ∑ u ∈ range R, (80 / 81 : ℝ) ^ (R - u) =
              ∑ x ∈ range R, (80 / 81 : ℝ) ^ (x + 1) := by
            rw [← sum_range_reflect (fun j => (80 / 81 : ℝ) ^ (j + 1)) R]
            refine sum_congr rfl fun x hx => ?_
            rw [mem_range] at hx
            congr 1; omega
          have h2 : ∑ x ∈ range R, (80 / 81 : ℝ) ^ (x + 1) ≤
              ∑ j ∈ range (R + 1), (80 / 81 : ℝ) ^ j := by
            rw [sum_range_succ']
            linarith [show (0 : ℝ) ≤ (80 / 81 : ℝ) ^ 0 by positivity]
          have hgeom : ∑ j ∈ range (R + 1), (80 / 81 : ℝ) ^ j ≤ 81 := by
            rw [geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (80 / 81 : ℝ) ^ (R + 1) := by positivity
            have heq : ((80 / 81 : ℝ) ^ (R + 1) - 1) / ((80 / 81 : ℝ) - 1) =
                81 * (1 - (80 / 81 : ℝ) ^ (R + 1)) := by ring
            linarith
          exact h1.le.trans (h2.trans hgeom)
      _ = 81 * (aSeq R : ℝ) := by ring
  exact_mod_cast hR

private lemma aSeq_tail_bound (R : ℕ) (hR : 1 ≤ R) :
    5 * aSeq R + 2 * ∑ u ∈ Ico 1 R, aSeq u ≤ 170 * aSeq (R - 1) := by
  have h1 : aSeq R ≤ aSeq (R - 1) + aSeq (R - 1) / 40 := by
    have := Nat.sub_add_cancel hR
    conv_lhs => rw [← this]
    simp [aSeq]
  have h2 : ∑ u ∈ Ico 1 R, aSeq u ≤ ∑ u ∈ range R, aSeq u :=
    sum_le_sum_of_subset (fun x hx => mem_range.mpr (mem_Ico.mp hx).2)
  have h3 : ∑ u ∈ range R, aSeq u ≤ 81 * aSeq (R - 1) + aSeq (R - 1) := by
    have := Nat.sub_add_cancel hR
    conv_lhs => rw [← this, sum_range_succ]
    have hs := aSeq_sum_le (R - 1)
    omega
  omega

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hle : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b =
          (∑ b ∈ t a, f b) + (∑ b ∈ s.biUnion t, f b) -
            ∑ b ∈ t a ∩ s.biUnion t, f b := by
        linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)]
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma dyadic_prime_recip_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 4 / (k : ℝ) := by
  set B := (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm : ∀ p ∈ B, (p : ℝ)⁻¹ * (k * Real.log 2) ≤ ((2 : ℝ) ^ k)⁻¹ * Real.log p := by
    intro p hp
    simp only [B, mem_filter, mem_Ico] at hp
    obtain ⟨⟨hp_lo, _⟩, hp_prime⟩ := hp
    have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hp_lo
    have hlog_le : (k : ℝ) * Real.log 2 ≤ Real.log p := by
      rw [← Real.log_pow]
      exact Real.log_le_log h2k_pos h2k_le
    calc
      (p : ℝ)⁻¹ * (k * Real.log 2)
        ≤ ((2 : ℝ) ^ k)⁻¹ * (k * Real.log 2) := by gcongr
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * Real.log p := by gcongr
  have hsum1 : (∑ p ∈ B, (p : ℝ)⁻¹) * (k * Real.log 2) ≤
      ((2 : ℝ) ^ k)⁻¹ * ∑ p ∈ B, Real.log p := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum hterm
  have hprod_dvd : ∏ p ∈ B, p ∣ primorial (2 ^ (k + 1)) := by
    refine Finset.prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) fun p hp => ?_
    simp only [B, mem_filter, mem_Ico] at hp
    exact hp.2.dvd_primorial_iff.mpr hp.1.2.le
  have hprod_le : ∏ p ∈ B, p ≤ 4 ^ (2 ^ (k + 1)) :=
    (Nat.le_of_dvd (primorial_pos _) hprod_dvd).trans (primorial_le_four_pow _)
  have hprod_pos : (0 : ℝ) < (∏ p ∈ B, (p : ℝ)) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hlog_sum : ∑ p ∈ B, Real.log p ≤ (2 : ℝ) ^ (k + 1) * (2 * Real.log 2) := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
    have hle : (∏ p ∈ B, (p : ℝ)) ≤ (4 : ℝ) ^ (2 ^ (k + 1)) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hprod_le
    calc
      Real.log (∏ p ∈ B, (p : ℝ))
        ≤ Real.log ((4 : ℝ) ^ (2 ^ (k + 1))) := Real.log_le_log hprod_pos hle
      _ = (2 ^ (k + 1) : ℕ) * Real.log 4 := Real.log_pow 4 (2 ^ (k + 1))
      _ = (2 : ℝ) ^ (k + 1) * (2 * Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
  have hden_pos : (0 : ℝ) < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2
  calc
    ∑ p ∈ B, (p : ℝ)⁻¹
      ≤ (((2 : ℝ) ^ k)⁻¹ * ∑ p ∈ B, Real.log p) / (k * Real.log 2) := by
        rwa [le_div_iff₀ hden_pos]
    _ ≤ (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (k + 1) * (2 * Real.log 2))) / (k * Real.log 2) := by
        gcongr
    _ = 4 / (k : ℝ) := by
        rw [pow_succ]
        field_simp [h2k_pos.ne', hk_pos.ne', hlog2.ne']
        ring

private lemma block_prime_recip_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) :
    ∑ p ∈ P.filter (fun p => 2 ^ aSeq n ≤ p ∧ p < 2 ^ aSeq (n + 1)), (p : ℝ)⁻¹ ≤ (1 / 10 : ℝ) := by
  set S := P.filter (fun p => 2 ^ aSeq n ≤ p ∧ p < 2 ^ aSeq (n + 1))
  have hsub : S ⊆ (Ico (aSeq n) (aSeq (n + 1))).biUnion
      (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [S, mem_filter] at hp
    obtain ⟨hpP, hlo, hhi⟩ := hp
    have hp_prime := hP p hpP
    have hlog_lo : aSeq n ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by norm_num) hp_prime.ne_zero).mpr hlo
    have hlog_hi : Nat.log 2 p < aSeq (n + 1) := by
      by_contra! h
      have := (Nat.le_log_iff_pow_le (by norm_num) hp_prime.ne_zero).mp h
      omega
    rw [mem_biUnion]
    refine ⟨Nat.log 2 p, mem_Ico.mpr ⟨hlog_lo, hlog_hi⟩, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hp_prime⟩⟩
    · exact Nat.pow_log_le_self 2 hp_prime.ne_zero
    · exact Nat.lt_pow_succ_log_self (by norm_num) p
  have hle1 : ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      ∑ k ∈ Ico (aSeq n) (aSeq (n + 1)),
        ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ := by
    calc
      ∑ p ∈ S, (p : ℝ)⁻¹
        ≤ ∑ p ∈ (Ico (aSeq n) (aSeq (n + 1))).biUnion
            (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (p : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Ico (aSeq n) (aSeq (n + 1)),
            ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ :=
          sum_biUnion_le_sum _ _ _ fun _ => by positivity
  have han_pos : (0 : ℝ) < aSeq n := by exact_mod_cast (lt_of_lt_of_le (by omega) (aSeq_ge n))
  have hle2 : ∑ k ∈ Ico (aSeq n) (aSeq (n + 1)),
        ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      ∑ _k ∈ Ico (aSeq n) (aSeq (n + 1)), (4 / (aSeq n : ℝ)) := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_Ico] at hk
    have hk1 : 1 ≤ k := by have := aSeq_ge n; omega
    calc
      ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹
        ≤ 4 / (k : ℝ) := dyadic_prime_recip_le k hk1
      _ ≤ 4 / (aSeq n : ℝ) := by gcongr; exact_mod_cast hk.1
  have hle3 : ∑ _k ∈ Ico (aSeq n) (aSeq (n + 1)), (4 / (aSeq n : ℝ)) ≤ (1 / 10 : ℝ) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hstep : ((aSeq (n + 1) - aSeq n : ℕ) : ℝ) ≤ (aSeq n : ℝ) / 40 := by
      have : (40 : ℝ) * ((aSeq (n + 1) - aSeq n : ℕ) : ℝ) ≤ (aSeq n : ℝ) := by
        exact_mod_cast aSeq_step_le n
      linarith
    calc
      ((aSeq (n + 1) - aSeq n : ℕ) : ℝ) * (4 / (aSeq n : ℝ))
        ≤ ((aSeq n : ℝ) / 40) * (4 / (aSeq n : ℝ)) := by gcongr
      _ = 1 / 10 := by field_simp [han_pos.ne']; norm_num
  exact hle1.trans (hle2.trans hle3)

/-! ## Step 2: Combinatorial helper identities -/

private lemma sum_powerset_card_le_neg_one {α : Type*} [DecidableEq α] (U : Finset α)
    (hU : U.Nonempty) (m : ℕ) :
    ∑ S ∈ U.powerset.filter (fun S => S.card ≤ m), (-1 : ℝ) ^ S.card =
      (-1 : ℝ) ^ m * (Nat.choose (U.card - 1) m : ℝ) := by
  induction m with
  | zero =>
    have hf : U.powerset.filter (fun S => S.card ≤ 0) = {∅} := by
      ext S
      simp only [mem_filter, mem_powerset, mem_singleton, Nat.le_zero, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset U, h⟩⟩
    rw [hf, sum_singleton]
    simp
  | succ m ih =>
    have hpart : U.powerset.filter (fun S => S.card ≤ m + 1) =
        U.powerset.filter (fun S => S.card ≤ m) ∪ U.powersetCard (m + 1) := by
      ext S
      simp only [mem_union, mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩; by_cases h : S.card ≤ m; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by omega⟩; exact ⟨h1, by omega⟩
    have hdisj : Disjoint (U.powerset.filter (fun S => S.card ≤ m)) (U.powersetCard (m + 1)) := by
      rw [disjoint_left]
      intro S h1 h2
      simp only [mem_filter, mem_powersetCard] at h1 h2
      omega
    rw [hpart, sum_union hdisj, ih]
    have hcard : ∑ S ∈ U.powersetCard (m + 1), (-1 : ℝ) ^ S.card =
        (-1 : ℝ) ^ (m + 1) * (Nat.choose U.card (m + 1) : ℝ) := by
      have : ∑ S ∈ U.powersetCard (m + 1), (-1 : ℝ) ^ S.card =
          ∑ _S ∈ U.powersetCard (m + 1), (-1 : ℝ) ^ (m + 1) :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
      rw [this, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hcard]
    have hUpos : 1 ≤ U.card := hU.card_pos
    have hch : Nat.choose U.card (m + 1) =
        Nat.choose (U.card - 1) m + Nat.choose (U.card - 1) (m + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hUpos, Nat.choose_succ_succ]
    have hchR : (Nat.choose U.card (m + 1) : ℝ) =
        (Nat.choose (U.card - 1) m : ℝ) + (Nat.choose (U.card - 1) (m + 1) : ℝ) := by
      exact_mod_cast hch
    rw [hchR]
    ring

private lemma sum_powerset_neg_one_of_nonempty {α : Type*} [DecidableEq α] (U : Finset α)
    (hU : U.Nonempty) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card = 0 := by
  have h1 := sum_powerset_card_le_neg_one U hU U.card
  have hf : U.powerset.filter (fun S => S.card ≤ U.card) = U.powerset := by
    ext S; simp only [mem_filter, mem_powerset, and_iff_left_iff_imp]; exact card_le_card
  rw [hf] at h1
  have hUpos : 1 ≤ U.card := hU.card_pos
  have hch : Nat.choose (U.card - 1) U.card = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simpa [hch] using h1

private lemma sum_powerset_card_gt_neg_one {α : Type*} [DecidableEq α] (U : Finset α)
    (hU : U.Nonempty) (m : ℕ) :
    ∑ S ∈ U.powerset.filter (fun S => m < S.card), (-1 : ℝ) ^ S.card =
      (-1 : ℝ) ^ (m + 1) * (Nat.choose (U.card - 1) m : ℝ) := by
  have hpart : U.powerset.filter (fun S => S.card ≤ m) ∪
      U.powerset.filter (fun S => m < S.card) = U.powerset := by
    ext S; simp only [mem_union, mem_filter, mem_powerset]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro h1; by_cases h : S.card ≤ m; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h1, by omega⟩
  have hdisj : Disjoint (U.powerset.filter (fun S => S.card ≤ m))
      (U.powerset.filter (fun S => m < S.card)) := by
    rw [disjoint_left]; intro S h1 h2; simp only [mem_filter] at h1 h2; omega
  have hsum := sum_union hdisj (f := fun S => (-1 : ℝ) ^ S.card)
  rw [hpart, sum_powerset_neg_one_of_nonempty U hU, sum_powerset_card_le_neg_one U hU m] at hsum
  linear_combination -hsum

private lemma sum_prod_factor_split {α : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B) (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ S ⊆ A ∪ B, P S ↔ P (S ∩ A)) (f : α → ℝ) :
    ∑ S ∈ (A ∪ B).powerset.filter P, (-1 : ℝ) ^ S.card * ∏ x ∈ S, f x =
      (∑ S₁ ∈ A.powerset.filter P, (-1 : ℝ) ^ S₁.card * ∏ x ∈ S₁, f x) *
      (∑ S₂ ∈ B.powerset, (-1 : ℝ) ^ S₂.card * ∏ x ∈ S₂, f x) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun S _ => (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    rw [mem_product, mem_filter, mem_powerset, mem_powerset]
    exact ⟨⟨inter_subset_right, (hP S hS.1).mp hS.2⟩, inter_subset_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [mem_filter, mem_powerset] at hS₁ hS₂
    have heq1 : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst heq
    have heq2 : S₁ ∩ B = S₂ ∩ B := congrArg Prod.snd heq
    have hs1 : S₁ = S₁ ∩ A ∪ S₁ ∩ B := by rw [← inter_union_distrib_left, inter_eq_left.mpr hS₁.1]
    have hs2 : S₂ = S₂ ∩ A ∪ S₂ ∩ B := by rw [← inter_union_distrib_left, inter_eq_left.mpr hS₂.1]
    rw [hs1, hs2, heq1, heq2]
  · intro p hmem
    rcases p with ⟨S₁, S₂⟩
    rw [mem_product, mem_filter, mem_powerset, mem_powerset] at hmem
    dsimp only at hmem
    rcases hmem with ⟨⟨hS₁A, hPS₁⟩, hS₂B⟩
    have hdisj1 : Disjoint S₁ B := disjoint_of_subset_left hS₁A hAB
    have hdisj2 : Disjoint S₂ A := disjoint_of_subset_left hS₂B hAB.symm
    have hI1 : (S₁ ∪ S₂) ∩ A = S₁ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hS₁A,
        Finset.disjoint_iff_inter_eq_empty.mp hdisj2, union_empty]
    have hI2 : (S₁ ∪ S₂) ∩ B = S₂ := by
      rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj1,
        empty_union, inter_eq_left.mpr hS₂B]
    refine ⟨S₁ ∪ S₂, mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union hS₁A hS₂B), ?_⟩, ?_⟩
    · rw [hP _ (union_subset_union hS₁A hS₂B), hI1]
      exact hPS₁
    · exact Prod.ext hI1 hI2
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    have hdisj : Disjoint (S ∩ A) (S ∩ B) := disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hAB)
    have hS_eq : S = S ∩ A ∪ S ∩ B := by rw [← inter_union_distrib_left, inter_eq_left.mpr hS.1]
    conv_lhs => rw [hS_eq, card_union_of_disjoint hdisj, pow_add, prod_union hdisj]
    ring

private lemma sum_powerset_one_sub {α : Type*} [DecidableEq α] (B : Finset α) (f : α → ℝ) :
    ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card * ∏ x ∈ S, f x = ∏ x ∈ B, (1 - f x) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [prod_insert ha, ← ih, powerset_insert, sum_union]
    · rw [sum_image]
      · have hcongr : ∑ x ∈ B.powerset, (-1 : ℝ) ^ (insert a x).card * ∏ y ∈ insert a x, f y =
            ∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * (-1) * (f a * ∏ y ∈ x, f y) := by
          refine sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (mem_powerset.mp hx h)
          rw [card_insert_of_notMem hax, prod_insert hax, pow_succ]
        rw [hcongr]
        calc
          (∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * ∏ y ∈ x, f y) +
              (∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * (-1) * (f a * ∏ y ∈ x, f y))
            = (∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * ∏ y ∈ x, f y) +
              (- f a) * (∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * ∏ y ∈ x, f y) := by
                congr 1; rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ = (1 - f a) * ∑ x ∈ B.powerset, (-1 : ℝ) ^ x.card * ∏ y ∈ x, f y := by ring
      · intro x hx y hy hxy
        rw [mem_coe, mem_powerset] at hx hy
        have hxa : a ∉ x := fun h => ha (hx h)
        have hya : a ∉ y := fun h => ha (hy h)
        exact (erase_insert hxa).symm.trans ((congrArg (fun s => erase s a) hxy).trans (erase_insert hya))
    · rw [disjoint_left]
      intro S h1 h2
      rw [mem_powerset] at h1
      rw [mem_image] at h2
      rcases h2 with ⟨x, _, rfl⟩
      exact ha (h1 (mem_insert_self a x))

/-! ## Step 3: Brun's sieve partitions and main-term/combinatorial bounds -/

private def PBlock (P : Finset ℕ) (R j : ℕ) : Finset ℕ :=
  P.filter (fun p => 2 ^ aSeq (R - j) ≤ p ∧ p < 2 ^ aSeq (R - j + 1))

private def QSet (P : Finset ℕ) (R j : ℕ) : Finset ℕ :=
  P.filter (fun p => 2 ^ aSeq (R - j) ≤ p ∧ p < 2 ^ aSeq R)

private lemma QSet_zero (P : Finset ℕ) (R : ℕ) : QSet P R 0 = ∅ := by
  ext p; simp [QSet]

private lemma QSet_mono (P : Finset ℕ) (R : ℕ) {l j : ℕ} (hlj : l ≤ j) (hjR : j ≤ R) :
    QSet P R l ⊆ QSet P R j := by
  intro p hp
  simp only [QSet, mem_filter] at hp ⊢
  refine ⟨hp.1, le_trans ?_ hp.2.1, hp.2.2⟩
  exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))

private lemma QSet_split (P : Finset ℕ) (R j : ℕ) (hj1 : 1 ≤ j) (hjR : j ≤ R) :
    QSet P R j = QSet P R (j - 1) ∪ PBlock P R j := by
  ext p
  simp only [QSet, PBlock, mem_union, mem_filter]
  have hsub : R - (j - 1) = R - j + 1 := by omega
  rw [hsub]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    by_cases h : 2 ^ aSeq (R - j + 1) ≤ p
    · exact Or.inl ⟨hp, h, hhi⟩
    · exact Or.inr ⟨hp, hlo, by omega⟩
  · rintro (⟨hp, hlo, hhi⟩ | ⟨hp, hlo, hhi⟩)
    · refine ⟨hp, le_trans ?_ hlo, hhi⟩
      exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))
    · refine ⟨hp, hlo, lt_of_lt_of_le hhi ?_⟩
      exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))

private lemma QSet_disjoint_PBlock (P : Finset ℕ) (R j : ℕ) (hj1 : 1 ≤ j) (hjR : j ≤ R) :
    Disjoint (QSet P R (j - 1)) (PBlock P R j) := by
  rw [disjoint_left]
  intro p h1 h2
  simp only [QSet, PBlock, mem_filter] at h1 h2
  have hsub : R - (j - 1) = R - j + 1 := by omega
  rw [hsub] at h1
  omega

private def chi (P : Finset ℕ) (R : ℕ) (S : Finset ℕ) : Prop :=
  ∀ j ∈ Icc 1 R, (S ∩ QSet P R j).card ≤ 2 * j + 3

private instance (P : Finset ℕ) (R : ℕ) : DecidablePred (chi P R) :=
  inferInstanceAs (DecidablePred fun S => ∀ j ∈ Icc 1 R, (S ∩ QSet P R j).card ≤ 2 * j + 3)

private noncomputable def jBad (P : Finset ℕ) (R : ℕ) (S : Finset ℕ) : ℕ :=
  let bad := (Icc 1 R).filter (fun j => 2 * j + 3 < (S ∩ QSet P R j).card)
  if h : bad.Nonempty then bad.min' h else 0

private lemma jBad_spec {P : Finset ℕ} {R : ℕ} {S : Finset ℕ} (hnot : ¬ chi P R S) :
    jBad P R S ∈ Icc 1 R ∧
    2 * jBad P R S + 3 < (S ∩ QSet P R (jBad P R S)).card ∧
    ∀ l ∈ Ico 1 (jBad P R S), (S ∩ QSet P R l).card ≤ 2 * l + 3 := by
  simp only [chi, not_forall, not_le] at hnot
  set bad := (Icc 1 R).filter (fun j => 2 * j + 3 < (S ∩ QSet P R j).card)
  have hne : bad.Nonempty := by
    rcases hnot with ⟨j, hj, hgt⟩
    exact ⟨j, mem_filter.mpr ⟨hj, hgt⟩⟩
  have hjB : jBad P R S = bad.min' hne := dif_pos hne
  have hmin := min'_mem bad hne
  rw [← hjB, mem_filter] at hmin
  refine ⟨hmin.1, hmin.2, fun l hl => ?_⟩
  rw [mem_Ico] at hl
  have hl_mem : l ∈ Icc 1 R := mem_Icc.mpr ⟨hl.1, hl.2.le.trans (mem_Icc.mp hmin.1).2⟩
  by_contra! hgt
  have hle := min'_le bad l (mem_filter.mpr ⟨hl_mem, hgt⟩)
  rw [← hjB] at hle
  omega

private lemma jBad_eq_iff_inter {P : Finset ℕ} {R j : ℕ} (hj : j ∈ Icc 1 R)
    {S : Finset ℕ} :
    (¬ chi P R S ∧ jBad P R S = j) ↔
      (¬ chi P R (S ∩ QSet P R j) ∧ jBad P R (S ∩ QSet P R j) = j) := by
  have hQ : ∀ l ∈ Icc 1 j, (S ∩ QSet P R j) ∩ QSet P R l = S ∩ QSet P R l := by
    intro l hl
    rw [inter_assoc, inter_eq_right.mpr (QSet_mono P R (mem_Icc.mp hl).2 (mem_Icc.mp hj).2)]
  constructor
  · rintro ⟨hnot, rfl⟩
    obtain ⟨hj1, hgt, hlt⟩ := jBad_spec hnot
    have hnot' : ¬ chi P R (S ∩ QSet P R (jBad P R S)) := by
      simp only [chi, not_forall, not_le]
      refine ⟨jBad P R S, hj1, ?_⟩
      rwa [hQ _ (mem_Icc.mpr ⟨(mem_Icc.mp hj1).1, le_rfl⟩)]
    refine ⟨hnot', ?_⟩
    obtain ⟨hj2, hgt2, hlt2⟩ := jBad_spec hnot'
    have h1 : jBad P R (S ∩ QSet P R (jBad P R S)) ≤ jBad P R S := by
      by_contra! hlt_bad
      have := hlt2 (jBad P R S) (mem_Ico.mpr ⟨(mem_Icc.mp hj1).1, hlt_bad⟩)
      rw [hQ _ (mem_Icc.mpr ⟨(mem_Icc.mp hj1).1, le_rfl⟩)] at this
      omega
    have h2 : jBad P R S ≤ jBad P R (S ∩ QSet P R (jBad P R S)) := by
      by_contra! hlt_bad
      have := hlt (jBad P R (S ∩ QSet P R (jBad P R S)))
        (mem_Ico.mpr ⟨(mem_Icc.mp hj2).1, hlt_bad⟩)
      rw [← hQ _ (mem_Icc.mpr ⟨(mem_Icc.mp hj2).1, hlt_bad.le⟩)] at this
      omega
    omega
  · rintro ⟨hnot', heq⟩
    obtain ⟨hj2, hgt2, hlt2⟩ := jBad_spec hnot'
    rw [heq] at hj2 hgt2 hlt2
    rw [hQ j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, le_rfl⟩)] at hgt2
    have hnot : ¬ chi P R S := by
      simp only [chi, not_forall, not_le]; exact ⟨j, hj, hgt2⟩
    obtain ⟨hj1, hgt1, hlt1⟩ := jBad_spec hnot
    refine ⟨hnot, ?_⟩
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt_bad | hgt_bad
    · have := hlt2 (jBad P R S) (mem_Ico.mpr ⟨(mem_Icc.mp hj1).1, hlt_bad⟩)
      rw [hQ _ (mem_Icc.mpr ⟨(mem_Icc.mp hj1).1, hlt_bad.le⟩)] at this
      omega
    · have := hlt1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt_bad⟩)
      omega

private lemma brun_comb_le (P T : Finset ℕ) (hTP : T ⊆ P) (R : ℕ) :
    ∑ S ∈ T.powerset.filter (chi P R), (-1 : ℝ) ^ S.card ≤ if T = ∅ then 1 else 0 := by
  by_cases hT : T = ∅
  · subst hT
    have h0 : chi P R ∅ := fun j _ => by simp [QSet]
    rw [powerset_empty, filter_singleton, if_pos h0, sum_singleton]
    simp
  rw [if_neg hT]
  have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hT
  by_cases hTQ : T ⊆ QSet P R R
  · have hsum_all : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card = 0 :=
      sum_powerset_neg_one_of_nonempty T hTne
    have hpart : T.powerset.filter (chi P R) ∪ T.powerset.filter (fun S => ¬ chi P R S) = T.powerset := by
      ext S; simp only [mem_union, mem_filter, mem_powerset]; tauto
    have hdisj : Disjoint (T.powerset.filter (chi P R)) (T.powerset.filter (fun S => ¬ chi P R S)) := by
      rw [disjoint_left]; intro S h1 h2; simp only [mem_filter] at h1 h2; exact h2.2 h1.2
    have hsplit := sum_union hdisj (f := fun S => (-1 : ℝ) ^ S.card)
    rw [hpart, hsum_all] at hsplit
    suffices hnonneg : 0 ≤ ∑ S ∈ T.powerset.filter (fun S => ¬ chi P R S), (-1 : ℝ) ^ S.card by
      linarith
    have hR1 : 1 ≤ R := by
      by_contra! hR0
      have h0 : R = 0 := by omega
      subst h0; rw [QSet_zero] at hTQ; exact hT (subset_empty.mp hTQ)
    set goodJ := (Icc 1 R).filter (fun j => T ⊆ QSet P R j)
    have hgoodJ_ne : goodJ.Nonempty := ⟨R, mem_filter.mpr ⟨mem_Icc.mpr ⟨hR1, le_rfl⟩, hTQ⟩⟩
    set j₀ := goodJ.min' hgoodJ_ne
    have hj₀_mem : j₀ ∈ Icc 1 R := (mem_filter.mp (min'_mem goodJ hgoodJ_ne)).1
    have hj₀_sub : T ⊆ QSet P R j₀ := (mem_filter.mp (min'_mem goodJ hgoodJ_ne)).2
    have hmaps : ∀ S ∈ T.powerset.filter (fun S => ¬ chi P R S), jBad P R S ∈ Icc 1 R := by
      intro S hS; exact (jBad_spec (mem_filter.mp hS).2).1
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_nonneg fun j hj => ?_
    have hj_mem := mem_Icc.mp hj
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have hnot_sub : ¬ T ⊆ QSet P R j := by
        intro hsub
        have hle := min'_le goodJ j (mem_filter.mpr ⟨hj, hsub⟩)
        change j₀ ≤ j at hle
        omega
      obtain ⟨x, hxT, hxQ⟩ := not_subset.mp hnot_sub
      have hBne : (T \ QSet P R j).Nonempty := ⟨x, mem_sdiff.mpr ⟨hxT, hxQ⟩⟩
      have hsplitT : T = T ∩ QSet P R j ∪ T \ QSet P R j := by
        ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hdisjT : Disjoint (T ∩ QSet P R j) (T \ QSet P R j) := by
        rw [disjoint_left]; intro y h1 h2; simp only [mem_inter, mem_sdiff] at h1 h2; exact h2.2 h1.2
      have hcong : (T.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j) =
          ((T ∩ QSet P R j) ∪ (T \ QSet P R j)).powerset.filter
            (fun S => ¬ chi P R S ∧ jBad P R S = j) := by
        ext S; simp only [mem_filter, mem_powerset, ← hsplitT]; tauto
      rw [hcong]
      have hP_cond : ∀ S ⊆ T ∩ QSet P R j ∪ T \ QSet P R j,
          (¬ chi P R S ∧ jBad P R S = j) ↔
          (¬ chi P R (S ∩ (T ∩ QSet P R j)) ∧ jBad P R (S ∩ (T ∩ QSet P R j)) = j) := by
        intro S hST
        rw [← hsplitT] at hST
        have hSQ : S ∩ (T ∩ QSet P R j) = S ∩ QSet P R j := by
          ext y; simp only [mem_inter]; exact ⟨fun ⟨hyS, _, hyQ⟩ => ⟨hyS, hyQ⟩, fun ⟨hyS, hyQ⟩ => ⟨hyS, hST hyS, hyQ⟩⟩
        rw [hSQ]
        exact jBad_eq_iff_inter hj
      have hfac := sum_prod_factor_split (T ∩ QSet P R j) (T \ QSet P R j) hdisjT
        (fun S => ¬ chi P R S ∧ jBad P R S = j) hP_cond (fun _ => 1)
      simp only [prod_const_one, mul_one] at hfac
      rw [hfac, sum_powerset_neg_one_of_nonempty _ hBne, mul_zero]
    · have hU_ne : (T ∩ PBlock P R j₀).Nonempty := by
        have hnot_prev : ¬ T ⊆ QSet P R (j₀ - 1) := by
          by_cases hj1 : j₀ = 1
          · rw [hj1, Nat.sub_self, QSet_zero]; exact fun h => hT (subset_empty.mp h)
          · intro hsub
            have hj_prev : j₀ - 1 ∈ Icc 1 R := mem_Icc.mpr ⟨by omega, by omega⟩
            have hle := min'_le goodJ (j₀ - 1) (mem_filter.mpr ⟨hj_prev, hsub⟩)
            change j₀ ≤ j₀ - 1 at hle
            omega
        obtain ⟨x, hxT, hxQ⟩ := not_subset.mp hnot_prev
        have hxQ0 := QSet_split P R j₀ (mem_Icc.mp hj₀_mem).1 (mem_Icc.mp hj₀_mem).2 ▸ hj₀_sub hxT
        rcases mem_union.mp hxQ0 with h1 | h2
        · exact absurd h1 hxQ
        · exact ⟨x, mem_inter.mpr ⟨hxT, h2⟩⟩
      set A := T ∩ QSet P R (j₀ - 1)
      set U := T ∩ PBlock P R j₀
      have hAU_disj : Disjoint A U :=
        disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right
            (QSet_disjoint_PBlock P R j₀ (mem_Icc.mp hj₀_mem).1 (mem_Icc.mp hj₀_mem).2))
      have hAU_eq : T = A ∪ U := by
        ext x
        simp only [A, U, mem_union, mem_inter]
        constructor
        · intro hxT
          have := QSet_split P R j₀ (mem_Icc.mp hj₀_mem).1 (mem_Icc.mp hj₀_mem).2 ▸ hj₀_sub hxT
          rcases mem_union.mp this with h1 | h2
          · exact Or.inl ⟨hxT, h1⟩
          · exact Or.inr ⟨hxT, h2⟩
        · rintro (⟨hxT, _⟩ | ⟨hxT, _⟩) <;> exact hxT
      let goodA := fun S₁ : Finset ℕ => ∀ l ∈ Icc 1 (j₀ - 1), (S₁ ∩ QSet P R l).card ≤ 2 * l + 3
      have hchar : ∀ S ⊆ A ∪ U,
          (¬ chi P R S ∧ jBad P R S = j₀) ↔
          (goodA (S ∩ A) ∧ 2 * j₀ + 3 < (S ∩ A).card + (S ∩ U).card) := by
        intro S hS
        rw [← hAU_eq] at hS
        have hSA_eq : S ∩ A = S ∩ QSet P R (j₀ - 1) := by
          ext x; simp only [A, mem_inter]; exact ⟨fun ⟨hxS, _, hxQ⟩ => ⟨hxS, hxQ⟩, fun ⟨hxS, hxQ⟩ => ⟨hxS, hS hxS, hxQ⟩⟩
        have hSU_eq : S ∩ U = S ∩ PBlock P R j₀ := by
          ext x; simp only [U, mem_inter]; exact ⟨fun ⟨hxS, _, hxP⟩ => ⟨hxS, hxP⟩, fun ⟨hxS, hxP⟩ => ⟨hxS, hS hxS, hxP⟩⟩
        have hdisjSU : Disjoint (S ∩ QSet P R (j₀ - 1)) (S ∩ PBlock P R j₀) :=
          disjoint_of_subset_left inter_subset_right
            (disjoint_of_subset_right inter_subset_right
              (QSet_disjoint_PBlock P R j₀ (mem_Icc.mp hj₀_mem).1 (mem_Icc.mp hj₀_mem).2))
        have hSQ_eq : S ∩ QSet P R j₀ = S ∩ QSet P R (j₀ - 1) ∪ S ∩ PBlock P R j₀ := by
          rw [QSet_split P R j₀ (mem_Icc.mp hj₀_mem).1 (mem_Icc.mp hj₀_mem).2, inter_union_distrib_left]
        have hcard_j0 : (S ∩ QSet P R j₀).card = (S ∩ A).card + (S ∩ U).card := by
          rw [hSQ_eq, card_union_of_disjoint hdisjSU, hSA_eq, hSU_eq]
        have hgoodA_iff : goodA (S ∩ A) ↔ ∀ l ∈ Ico 1 j₀, (S ∩ QSet P R l).card ≤ 2 * l + 3 := by
          refine forall₂_congr fun l hl => ?_
          have hl1 : l ≤ j₀ - 1 := by simp only [mem_Icc] at hl ⊢; omega
          have hsubQ : QSet P R l ⊆ QSet P R (j₀ - 1) :=
            QSet_mono P R hl1 (by have := mem_Icc.mp hj₀_mem; omega)
          rw [hSA_eq, inter_assoc, inter_eq_right.mpr hsubQ]
        constructor
        · rintro ⟨hnot, heq⟩
          obtain ⟨_, hgt, hlt⟩ := jBad_spec hnot
          rw [heq] at hgt hlt
          refine ⟨hgoodA_iff.mpr fun l hl => hlt l hl, ?_⟩
          rwa [← hcard_j0]
        · rintro ⟨hg, hgt⟩
          have hg' := hgoodA_iff.mp hg
          have hgt' : 2 * j₀ + 3 < (S ∩ QSet P R j₀).card := by rwa [hcard_j0]
          have hnot : ¬ chi P R S := by
            simp only [chi, not_forall, not_le]; exact ⟨j₀, hj₀_mem, hgt'⟩
          obtain ⟨hj1, hgt1, hlt1⟩ := jBad_spec hnot
          refine ⟨hnot, ?_⟩
          by_contra! hne
          rcases lt_or_gt_of_ne hne with hlt_bad | hgt_bad
          · have := hg' (jBad P R S) (mem_Ico.mpr ⟨(mem_Icc.mp hj1).1, hlt_bad⟩)
            omega
          · have := hlt1 j₀ (mem_Ico.mpr ⟨(mem_Icc.mp hj₀_mem).1, hgt_bad⟩)
            omega
      set sigmaSet := ((A.powerset.filter goodA).sigma fun S₁ =>
        U.powerset.filter (fun S₂ => 2 * j₀ + 3 - S₁.card < S₂.card))
      have hS1_le : ∀ S₁ ∈ A.powerset.filter goodA, S₁.card ≤ 2 * j₀ + 1 := by
        intro S₁ hS₁
        simp only [mem_filter, mem_powerset] at hS₁
        by_cases hj1 : j₀ = 1
        · have : A = ∅ := by simp [A, hj1, QSet_zero]
          rw [this] at hS₁
          have : S₁ = ∅ := subset_empty.mp hS₁.1
          simp [this]
        · have hj_mem' : j₀ - 1 ∈ Icc 1 (j₀ - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
          have h1 := hS₁.2 (j₀ - 1) hj_mem'
          have h2 : S₁ ⊆ QSet P R (j₀ - 1) := hS₁.1.trans inter_subset_right
          rw [inter_eq_left.mpr h2] at h1
          omega
      have hbij : ∑ S ∈ (T.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j₀),
            (-1 : ℝ) ^ S.card =
          ∑ x ∈ sigmaSet, (-1 : ℝ) ^ (x.1.card + x.2.card) := by
        refine sum_bij (fun S _ => ⟨S ∩ A, S ∩ U⟩) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [mem_filter, mem_powerset] at hS
          have hS' : S ⊆ A ∪ U := hAU_eq ▸ hS.1.1
          obtain ⟨hg, hgt⟩ := (hchar S hS').mp ⟨hS.1.2, hS.2⟩
          rw [mem_sigma, mem_filter, mem_powerset, mem_filter, mem_powerset]
          dsimp only
          refine ⟨⟨inter_subset_right, hg⟩, inter_subset_right, ?_⟩
          have hle := hS1_le (S ∩ A) (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hg⟩)
          omega
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [mem_filter, mem_powerset] at hS₁ hS₂
          have h1 : S₁ ∩ A = S₂ ∩ A := congrArg Sigma.fst heq
          have h2 : S₁ ∩ U = S₂ ∩ U := congrArg Sigma.snd heq
          have hs1 : S₁ = S₁ ∩ A ∪ S₁ ∩ U := by
            rw [← inter_union_distrib_left, ← hAU_eq, inter_eq_left.mpr hS₁.1.1]
          have hs2 : S₂ = S₂ ∩ A ∪ S₂ ∩ U := by
            rw [← inter_union_distrib_left, ← hAU_eq, inter_eq_left.mpr hS₂.1.1]
          rw [hs1, hs2, h1, h2]
        · intro p hmem
          rcases p with ⟨S₁, S₂⟩
          rw [mem_sigma, mem_filter, mem_powerset, mem_filter, mem_powerset] at hmem
          dsimp only at hmem
          rcases hmem with ⟨⟨hS₁A, hg⟩, hS₂U, hgt⟩
          refine ⟨S₁ ∪ S₂, ?_, ?_⟩
          · have hsubAU : S₁ ∪ S₂ ⊆ A ∪ U := union_subset_union hS₁A hS₂U
            have hdisj1 : Disjoint S₁ U := disjoint_of_subset_left hS₁A hAU_disj
            have hdisj2 : Disjoint S₂ A := disjoint_of_subset_left hS₂U hAU_disj.symm
            have h1 : (S₁ ∪ S₂) ∩ A = S₁ := by
              rw [union_inter_distrib_right, inter_eq_left.mpr hS₁A,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj2, union_empty]
            have h2 : (S₁ ∪ S₂) ∩ U = S₂ := by
              rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj1,
                empty_union, inter_eq_left.mpr hS₂U]
            have hsubAU' : S₁ ∪ S₂ ⊆ T := by rw [hAU_eq]; exact hsubAU
            have hpair := (hchar (S₁ ∪ S₂) hsubAU).mpr ⟨by rwa [h1], by rw [h1, h2]; omega⟩
            simp only [mem_filter, mem_powerset]
            exact ⟨⟨hsubAU', hpair.1⟩, hpair.2⟩
          · have hdisj1 : Disjoint S₁ U := disjoint_of_subset_left hS₁A hAU_disj
            have hdisj2 : Disjoint S₂ A := disjoint_of_subset_left hS₂U hAU_disj.symm
            have hI1 : (S₁ ∪ S₂) ∩ A = S₁ := by
              rw [union_inter_distrib_right, inter_eq_left.mpr hS₁A,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj2, union_empty]
            have hI2' : (S₁ ∪ S₂) ∩ U = S₂ := by
              rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj1,
                empty_union, inter_eq_left.mpr hS₂U]
            exact Sigma.ext hI1 (heq_of_eq hI2')
        · intro S hS
          simp only [mem_filter, mem_powerset] at hS
          have hdisj : Disjoint (S ∩ A) (S ∩ U) := disjoint_of_subset_left inter_subset_right
            (disjoint_of_subset_right inter_subset_right hAU_disj)
          have hs : S = S ∩ A ∪ S ∩ U := by
            rw [← inter_union_distrib_left, ← hAU_eq, inter_eq_left.mpr hS.1.1]
          conv_lhs => rw [hs, card_union_of_disjoint hdisj]
      rw [hbij, Finset.sum_sigma]
      refine sum_nonneg fun S₁ hS₁ => ?_
      have hle := hS1_le S₁ hS₁
      simp_rw [pow_add, ← mul_sum]
      rw [sum_powerset_card_gt_neg_one U hU_ne (2 * j₀ + 3 - S₁.card)]
      have hexp : (-1 : ℝ) ^ S₁.card * (-1 : ℝ) ^ (2 * j₀ + 3 - S₁.card + 1) = 1 := by
        rw [← pow_add]
        have : S₁.card + (2 * j₀ + 3 - S₁.card + 1) = 2 * (j₀ + 2) := by omega
        rw [this, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ S₁.card * ((-1 : ℝ) ^ (2 * j₀ + 3 - S₁.card + 1) *
            (Nat.choose (U.card - 1) (2 * j₀ + 3 - S₁.card) : ℝ))
          = ((-1 : ℝ) ^ S₁.card * (-1 : ℝ) ^ (2 * j₀ + 3 - S₁.card + 1)) *
              (Nat.choose (U.card - 1) (2 * j₀ + 3 - S₁.card) : ℝ) := by ring
        _ = (Nat.choose (U.card - 1) (2 * j₀ + 3 - S₁.card) : ℝ) := by rw [hexp, one_mul]
        _ ≥ 0 := by positivity
    · have hempty : (T.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro S hS
        simp only [mem_filter, mem_powerset] at hS
        obtain ⟨⟨hST, hnot⟩, hj_eq⟩ := hS
        obtain ⟨hj1, hgt1, _⟩ := jBad_spec hnot
        rw [hj_eq] at hgt1
        have hsub_j0 : S ⊆ QSet P R j₀ := hST.trans hj₀_sub
        have heq_j0 : S ∩ QSet P R j = S ∩ QSet P R j₀ := by
          rw [inter_eq_left.mpr (hsub_j0.trans (QSet_mono P R hgt.le hj_mem.2)),
            inter_eq_left.mpr hsub_j0]
        have hle_j0 : (S ∩ QSet P R j₀).card ≤ 2 * j₀ + 3 :=
          (jBad_spec hnot).2.2 j₀ (mem_Ico.mpr ⟨(mem_Icc.mp hj₀_mem).1, by omega⟩)
        rw [← heq_j0] at hle_j0
        omega
      rw [hempty, sum_empty]
  · obtain ⟨x, hxT, hxQ⟩ := not_subset.mp hTQ
    have hBne : (T \ QSet P R R).Nonempty := ⟨x, mem_sdiff.mpr ⟨hxT, hxQ⟩⟩
    have hsplitT : T = T ∩ QSet P R R ∪ T \ QSet P R R := by
      ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdisjT : Disjoint (T ∩ QSet P R R) (T \ QSet P R R) := by
      rw [disjoint_left]; intro y h1 h2; simp only [mem_inter, mem_sdiff] at h1 h2; exact h2.2 h1.2
    have hP_cond : ∀ S ⊆ T ∩ QSet P R R ∪ T \ QSet P R R,
        chi P R S ↔ chi P R (S ∩ (T ∩ QSet P R R)) := by
      intro S hST
      rw [← hsplitT] at hST
      refine forall₂_congr fun j hj => ?_
      have hsubQ : QSet P R j ⊆ QSet P R R := QSet_mono P R (mem_Icc.mp hj).2 le_rfl
      have h1 : (S ∩ (T ∩ QSet P R R)) ∩ QSet P R j = S ∩ QSet P R j := by
        ext y; simp only [mem_inter]; exact ⟨fun ⟨⟨hyS, _, _⟩, hyQ⟩ => ⟨hyS, hyQ⟩,
          fun ⟨hyS, hyQ⟩ => ⟨⟨hyS, hST hyS, hsubQ hyQ⟩, hyQ⟩⟩
      rw [h1]
    rw [hsplitT]
    have hfac := sum_prod_factor_split (T ∩ QSet P R R) (T \ QSet P R R) hdisjT
      (chi P R) hP_cond (fun _ => 1)
    simp only [prod_const_one, mul_one] at hfac
    rw [hfac, sum_powerset_neg_one_of_nonempty _ hBne, mul_zero]

/-! ## Step 4: Main-term lower bound and remainder cardinality bound -/

private lemma factorial_mul_sum_powersetCard {α : Type*} [DecidableEq α]
    (Q : Finset α) (m : ℕ) (f : α → ℝ) (hf : ∀ x ∈ Q, 0 ≤ f x) :
    (m.factorial : ℝ) * ∑ S ∈ Q.powersetCard m, ∏ x ∈ S, f x ≤ (∑ x ∈ Q, f x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * ∑ S ∈ Q.powersetCard (m + 1), ∏ x ∈ S, f x =
        ∑ p ∈ Q, f p * ∑ S' ∈ (Q.erase p).powersetCard m, ∏ x ∈ S', f x := by
      have h1 : ((m + 1 : ℕ) : ℝ) * ∑ S ∈ Q.powersetCard (m + 1), ∏ x ∈ S, f x =
          ∑ x ∈ (Q.powersetCard (m + 1)).sigma (fun S => S), ∏ y ∈ x.1, f y := by
        rw [Finset.sum_sigma, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        dsimp only
        rw [sum_const, (mem_powersetCard.mp hS).2, nsmul_eq_mul]
      have h2 : ∑ p ∈ Q, f p * ∑ S' ∈ (Q.erase p).powersetCard m, ∏ x ∈ S', f x =
          ∑ y ∈ Q.sigma (fun p => (Q.erase p).powersetCard m), f y.1 * ∏ x ∈ y.2, f x := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun p _ => by rw [mul_sum]
      rw [h1, h2]
      refine sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
      · intro p hmem
        rcases p with ⟨S, p⟩
        rw [mem_sigma, mem_powersetCard] at hmem
        dsimp only at hmem
        rw [mem_sigma, mem_powersetCard]
        dsimp only
        refine ⟨hmem.1.1 hmem.2, ?_, ?_⟩
        · exact erase_subset_erase p hmem.1.1
        · rw [card_erase_of_mem hmem.2, hmem.1.2]; omega
      · intro p1 h1 p2 h2 heq
        rcases p1 with ⟨S₁, p₁⟩
        rcases p2 with ⟨S₂, p₂⟩
        rw [mem_sigma, mem_powersetCard] at h1 h2
        dsimp only at h1 h2 heq
        have hp : p₁ = p₂ := congrArg Sigma.fst heq
        have hS : S₁.erase p₁ = S₂.erase p₂ := congrArg Sigma.snd heq
        have heqS : S₁ = S₂ := by
          rw [← insert_erase h1.2, ← insert_erase h2.2, hS, hp]
        exact Sigma.ext heqS (heq_of_eq hp)
      · intro q hmem
        rcases q with ⟨p, S'⟩
        rw [mem_sigma, mem_powersetCard] at hmem
        dsimp only at hmem
        have hpS' : p ∉ S' := fun h => (mem_erase.mp (hmem.2.1 h)).1 rfl
        refine ⟨⟨insert p S', p⟩, ?_, ?_⟩
        · rw [mem_sigma, mem_powersetCard]
          dsimp only
          refine ⟨⟨insert_subset_iff.mpr ⟨hmem.1, hmem.2.1.trans (erase_subset _ _)⟩, ?_⟩,
            mem_insert_self p S'⟩
          rw [card_insert_of_notMem hpS', hmem.2.2]
        · exact Sigma.ext rfl (heq_of_eq (erase_insert hpS'))
      · intro p hmem
        rcases p with ⟨S, p⟩
        rw [mem_sigma, mem_powersetCard] at hmem
        dsimp only at hmem ⊢
        have hS : insert p (S.erase p) = S := insert_erase hmem.2
        have hp : p ∉ S.erase p := notMem_erase p S
        conv_lhs => rw [← hS, prod_insert hp]
    have hle_sum : ∑ p ∈ Q, f p * ∑ S' ∈ (Q.erase p).powersetCard m, ∏ x ∈ S', f x ≤
        ∑ p ∈ Q, f p * ∑ S' ∈ Q.powersetCard m, ∏ x ∈ S', f x := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hf p hp)
      exact sum_le_sum_of_subset_of_nonneg
        (fun S' hS' => mem_powersetCard.mpr ⟨(mem_powersetCard.mp hS').1.trans (erase_subset _ _),
          (mem_powersetCard.mp hS').2⟩)
        (fun S' hS' _ => prod_nonneg fun x hx => hf x ((mem_powersetCard.mp hS').1 hx))
    rw [← sum_mul] at hle_sum
    have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_assoc, hstep]
    calc
      (m.factorial : ℝ) * ∑ p ∈ Q, f p * ∑ S' ∈ (Q.erase p).powersetCard m, ∏ x ∈ S', f x
        ≤ (m.factorial : ℝ) * ((∑ p ∈ Q, f p) * ∑ S' ∈ Q.powersetCard m, ∏ x ∈ S', f x) := by
          gcongr
      _ = (∑ p ∈ Q, f p) * ((m.factorial : ℝ) * ∑ S' ∈ Q.powersetCard m, ∏ x ∈ S', f x) := by ring
      _ ≤ (∑ p ∈ Q, f p) * (∑ x ∈ Q, f x) ^ m := by
          gcongr
          exact sum_nonneg hf
      _ = (∑ x ∈ Q, f x) ^ (m + 1) := by ring

private lemma pow_le_three_pow_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with - | m
    · norm_num
    · have hkpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hexp : (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ 3 := by
        have h1 : 1 + 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))]
        have h2 := pow_le_pow_left₀ (by positivity) h1 (m + 1)
        rw [← Real.exp_nat_mul] at h2
        have hmul : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
          field_simp [hkpos.ne']
        rw [hmul] at h2
        exact h2.trans (by linarith [Real.exp_one_lt_d9])
      have hk1 : ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1) =
          ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp [hkpos.ne']
      have hfac : ((m + 1 + 1).factorial : ℝ) =
          ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [pow_succ _ (m + 1), hfac]
      calc
        ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ)
          = ((m + 1 + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) := by
            rw [← hk1]; ring
        _ ≤ ((m + 1 + 1 : ℕ) : ℝ) * (((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) * 3) := by
            gcongr
        _ = (3 : ℝ) ^ (m + 1 + 1) * (((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by
            rw [pow_succ]; ring

private lemma QSet_recip_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (R j : ℕ)
    (hjR : j ≤ R) :
    ∑ p ∈ QSet P R j, (p : ℝ)⁻¹ ≤ (j : ℝ) / 10 := by
  induction j with
  | zero => simp [QSet_zero]
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := by omega
    rw [QSet_split P R (j + 1) hj1 hjR,
      sum_union (QSet_disjoint_PBlock P R (j + 1) hj1 hjR)]
    simp only [Nat.add_sub_cancel]
    have h1 := ih (by omega)
    have h2 : ∑ p ∈ PBlock P R (j + 1), (p : ℝ)⁻¹ ≤ (1 / 10 : ℝ) := by
      simpa [PBlock, Nat.sub_add_cancel hjR] using block_prime_recip_le P hP (R - (j + 1))
    push_cast
    linarith

private lemma exp_one_fifth_le_two : Real.exp (1 / 5 : ℝ) ≤ 2 := by
  have h5 : Real.exp (1 / 5 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  by_contra! hgt
  have h5' := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
  linarith

private lemma main_term_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (R : ℕ)
    (hPR : ∀ p ∈ P, p < 2 ^ aSeq R) :
    (1 / 2 : ℝ) * (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤
      ∑ S ∈ P.powerset.filter (chi P R), (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹ := by
  set V : Finset ℕ → ℝ := fun A => ∏ p ∈ A, (1 - (p : ℝ)⁻¹)
  have hV_pos : ∀ A ⊆ P, 0 < V A := by
    intro A hAP
    refine prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (hAP hp)).two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hpart : P.powerset.filter (chi P R) ∪ P.powerset.filter (fun S => ¬ chi P R S) = P.powerset := by
    ext S; simp only [mem_union, mem_filter, mem_powerset]; tauto
  have hdisj : Disjoint (P.powerset.filter (chi P R)) (P.powerset.filter (fun S => ¬ chi P R S)) := by
    rw [disjoint_left]; intro S h1 h2; simp only [mem_filter] at h1 h2; exact h2.2 h1.2
  have hsum_all : (∑ S ∈ P.powerset.filter (chi P R) ∪ P.powerset.filter (fun S => ¬ chi P R S),
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹) =
      (∑ S ∈ P.powerset.filter (chi P R), (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹) +
      (∑ S ∈ P.powerset.filter (fun S => ¬ chi P R S), (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹) :=
    sum_union hdisj
  rw [hpart, sum_powerset_one_sub] at hsum_all
  change V P = _ + _ at hsum_all
  suffices herr : ∑ S ∈ P.powerset.filter (fun S => ¬ chi P R S),
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * V P by
    linarith
  have hmaps : ∀ S ∈ P.powerset.filter (fun S => ¬ chi P R S), jBad P R S ∈ Icc 1 R := by
    intro S hS; exact (jBad_spec (mem_filter.mp hS).2).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ Icc 1 R,
      ∑ S ∈ (P.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j),
          (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹ ≤
        (2 * (3 / 20 : ℝ) ^ 4 * (9 / 200 : ℝ) ^ j) * V P := by
    intro j hj
    have hj_mem := mem_Icc.mp hj
    have hQsub : QSet P R j ⊆ P := filter_subset _ _
    have hsplitP : P = QSet P R j ∪ (P \ QSet P R j) := by
      ext p; simp only [mem_union, mem_sdiff]
      exact ⟨fun hp => by by_cases hq : p ∈ QSet P R j <;> tauto,
        fun h => by rcases h with h | h; exact hQsub h; exact h.1⟩
    have hdisjP : Disjoint (QSet P R j) (P \ QSet P R j) := disjoint_sdiff_self_right
    have hcong : (P.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j) =
        (QSet P R j ∪ (P \ QSet P R j)).powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j) := by
      ext S; simp only [mem_filter, mem_powerset, ← hsplitP]; tauto
    rw [hcong]
    have hP_cond : ∀ S ⊆ QSet P R j ∪ (P \ QSet P R j),
        (¬ chi P R S ∧ jBad P R S = j) ↔
        (¬ chi P R (S ∩ QSet P R j) ∧ jBad P R (S ∩ QSet P R j) = j) := by
      intro S _; exact jBad_eq_iff_inter hj
    rw [sum_prod_factor_split (QSet P R j) (P \ QSet P R j) hdisjP
      (fun S => ¬ chi P R S ∧ jBad P R S = j) hP_cond (fun p => (p : ℝ)⁻¹)]
    rw [sum_powerset_one_sub]
    change _ * V (P \ QSet P R j) ≤ _
    have hVP_eq : V P = V (QSet P R j) * V (P \ QSet P R j) := by
      conv_lhs => rw [hsplitP, show V (QSet P R j ∪ P \ QSet P R j) =
        ∏ p ∈ QSet P R j ∪ P \ QSet P R j, (1 - (p : ℝ)⁻¹) from rfl, prod_union hdisjP]
    have hVQ_pos : 0 < V (QSet P R j) := hV_pos _ hQsub
    have hVPQ_nn : 0 ≤ V (P \ QSet P R j) := (hV_pos _ sdiff_subset).le
    have hVQ_inv : (V (QSet P R j))⁻¹ ≤ (2 : ℝ) ^ j := by
      rw [show (V (QSet P R j))⁻¹ = ∏ p ∈ QSet P R j, (1 - (p : ℝ)⁻¹)⁻¹ from by
        simp [V, prod_inv_distrib]]
      have hterm : ∀ p ∈ QSet P R j, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (hQsub hp)).two_le
        have hinv2 : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
        have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith
        have hle_exp : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ h1p]
          have hsq : 0 ≤ (p : ℝ)⁻¹ * (1 - 2 * (p : ℝ)⁻¹) := by
            nlinarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity]
          linarith
        exact hle_exp.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])
      calc
        ∏ p ∈ QSet P R j, (1 - (p : ℝ)⁻¹)⁻¹
          ≤ ∏ p ∈ QSet P R j, Real.exp (2 * (p : ℝ)⁻¹) :=
            prod_le_prod (fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (hQsub hp)).two_le
              have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
              have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith
              exact inv_nonneg.mpr h1p.le) hterm
        _ = Real.exp (∑ p ∈ QSet P R j, 2 * (p : ℝ)⁻¹) := by rw [Real.exp_sum]
        _ = Real.exp (2 * ∑ p ∈ QSet P R j, (p : ℝ)⁻¹) := by rw [← mul_sum]
        _ ≤ Real.exp (2 * ((j : ℝ) / 10)) := by
            gcongr; exact QSet_recip_sum_le P hP R j hj_mem.2
        _ = (Real.exp (1 / 5 : ℝ)) ^ j := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_fifth_le_two j
    set Qj := QSet P R j
    have hsub_fib : (Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j)) ⊆
        Qj.powerset.filter (fun S => 2 * j + 4 ≤ S.card) := by
      intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      refine ⟨hS.1, ?_⟩
      obtain ⟨_, hgt, _⟩ := jBad_spec hS.2.1
      rw [hS.2.2, inter_eq_left.mpr hS.1] at hgt
      omega
    have hsum_abs : ∑ S₁ ∈ Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j),
          (-1 : ℝ) ^ S₁.card * ∏ p ∈ S₁, (p : ℝ)⁻¹ ≤
        ∑ S₁ ∈ Qj.powerset.filter (fun S => 2 * j + 4 ≤ S.card), ∏ p ∈ S₁, (p : ℝ)⁻¹ := by
      calc
        ∑ S₁ ∈ Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j),
            (-1 : ℝ) ^ S₁.card * ∏ p ∈ S₁, (p : ℝ)⁻¹
          ≤ ∑ S₁ ∈ Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j),
              ∏ p ∈ S₁, (p : ℝ)⁻¹ := by
            refine sum_le_sum fun S₁ _ => ?_
            have hprod_nn : 0 ≤ ∏ p ∈ S₁, (p : ℝ)⁻¹ := prod_nonneg fun _ _ => by positivity
            have hpow_le : (-1 : ℝ) ^ S₁.card ≤ 1 := by
              rcases neg_one_pow_eq_or ℝ S₁.card with h | h <;> linarith
            nlinarith
        _ ≤ ∑ S₁ ∈ Qj.powerset.filter (fun S => 2 * j + 4 ≤ S.card),
              ∏ p ∈ S₁, (p : ℝ)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ => prod_nonneg fun _ _ => by positivity
    have hcard_split : ∑ S₁ ∈ Qj.powerset.filter (fun S => 2 * j + 4 ≤ S.card),
          ∏ p ∈ S₁, (p : ℝ)⁻¹ =
        ∑ m ∈ Icc (2 * j + 4) Qj.card, ∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹ := by
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (2 * j + 4) Qj.card)]
      · refine sum_congr rfl fun m hm => sum_congr ?_ fun _ _ => rfl
        have hm_ge := (mem_Icc.mp hm).1
        ext S
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · intro S hS
        simp only [mem_filter, mem_powerset] at hS
        exact mem_Icc.mpr ⟨hS.2, card_le_card hS.1⟩
    have hm_bound : ∀ m : ℕ, 2 * j + 4 ≤ m →
        ∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹ ≤ (3 / 20 : ℝ) ^ m := by
      intro m hm
      have hf_nn : ∀ p ∈ Qj, 0 ≤ (p : ℝ)⁻¹ := fun _ _ => by positivity
      have h1 := factorial_mul_sum_powersetCard Qj m (fun p => (p : ℝ)⁻¹) hf_nn
      have h2 : ∑ p ∈ Qj, (p : ℝ)⁻¹ ≤ (j : ℝ) / 10 := QSet_recip_sum_le P hP R j hj_mem.2
      have h3 := pow_le_three_pow_mul_factorial m
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hsum_le : ∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹ ≤
          ((3 * ((j : ℝ) / 10)) / (m : ℝ)) ^ m := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        calc
          (∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹) * (m : ℝ) ^ m
            ≤ (∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹) * ((3 : ℝ) ^ m * (m.factorial : ℝ)) := by
              gcongr
          _ = (3 : ℝ) ^ m * ((m.factorial : ℝ) * ∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹) := by ring
          _ ≤ (3 : ℝ) ^ m * (∑ p ∈ Qj, (p : ℝ)⁻¹) ^ m := by gcongr
          _ ≤ (3 : ℝ) ^ m * ((j : ℝ) / 10) ^ m := by gcongr
          _ = (3 * ((j : ℝ) / 10)) ^ m := by rw [← mul_pow]
      have hbase : 3 * ((j : ℝ) / 10) / (m : ℝ) ≤ (3 / 20 : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        have : (2 : ℝ) * j ≤ m := by exact_mod_cast (by omega : 2 * j ≤ m)
        linarith
      exact hsum_le.trans (pow_le_pow_left₀ (by positivity) hbase m)
    have htail_geom : ∑ m ∈ Icc (2 * j + 4) Qj.card, (3 / 20 : ℝ) ^ m ≤
        2 * (3 / 20 : ℝ) ^ (2 * j + 4) := by
      by_cases hle : 2 * j + 4 ≤ Qj.card
      · have hIcc : ∑ m ∈ Icc (2 * j + 4) Qj.card, (3 / 20 : ℝ) ^ m =
            (3 / 20 : ℝ) ^ (2 * j + 4) * ∑ t ∈ range (Qj.card - (2 * j + 4) + 1), (3 / 20 : ℝ) ^ t := by
          rw [mul_sum]
          refine sum_bij (fun m _ => m - (2 * j + 4)) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
          · intro m1 hm1 m2 hm2 heq; rw [mem_Icc] at hm1 hm2; omega
          · intro t ht; rw [mem_range] at ht; exact ⟨2 * j + 4 + t, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [mem_Icc] at hm; rw [← pow_add]; congr 1; omega
        rw [hIcc, geom_sum_eq (by norm_num)]
        have hgeom_le : (((3 / 20 : ℝ) ^ (Qj.card - (2 * j + 4) + 1) - 1) / ((3 / 20 : ℝ) - 1)) ≤ 2 := by
          have hnn : (0 : ℝ) ≤ (3 / 20 : ℝ) ^ (Qj.card - (2 * j + 4) + 1) := by positivity
          have heq : (((3 / 20 : ℝ) ^ (Qj.card - (2 * j + 4) + 1) - 1) / ((3 / 20 : ℝ) - 1)) =
              (20 / 17 : ℝ) * (1 - (3 / 20 : ℝ) ^ (Qj.card - (2 * j + 4) + 1)) := by ring
          linarith
        calc
          (3 / 20 : ℝ) ^ (2 * j + 4) *
              (((3 / 20 : ℝ) ^ (Qj.card - (2 * j + 4) + 1) - 1) / ((3 / 20 : ℝ) - 1))
            ≤ (3 / 20 : ℝ) ^ (2 * j + 4) * 2 := by gcongr
          _ = 2 * (3 / 20 : ℝ) ^ (2 * j + 4) := by ring
      · have : Icc (2 * j + 4) Qj.card = ∅ := Icc_eq_empty (by omega)
        rw [this, sum_empty]
        positivity
    have hcoeff : ∑ S₁ ∈ Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j),
          (-1 : ℝ) ^ S₁.card * ∏ p ∈ S₁, (p : ℝ)⁻¹ ≤
        2 * (3 / 20 : ℝ) ^ (2 * j + 4) := by
      refine hsum_abs.trans (hcard_split.le.trans ?_)
      have h1 : ∑ m ∈ Icc (2 * j + 4) Qj.card, ∑ S₁ ∈ Qj.powersetCard m, ∏ p ∈ S₁, (p : ℝ)⁻¹ ≤
          ∑ m ∈ Icc (2 * j + 4) Qj.card, (3 / 20 : ℝ) ^ m :=
        sum_le_sum fun m hm => hm_bound m (mem_Icc.mp hm).1
      exact h1.trans htail_geom
    have h2j_eq : (2 : ℝ) ^ j * (2 * (3 / 20 : ℝ) ^ (2 * j + 4)) =
        2 * (3 / 20 : ℝ) ^ 4 * (9 / 200 : ℝ) ^ j := by
      rw [pow_add, pow_mul]
      have h1 : (2 : ℝ) ^ j * ((3 / 20 : ℝ) ^ 2) ^ j = (9 / 200 : ℝ) ^ j := by
        rw [← mul_pow]
        congr 1
        norm_num
      calc
        (2 : ℝ) ^ j * (2 * (((3 / 20 : ℝ) ^ 2) ^ j * (3 / 20 : ℝ) ^ 4))
          = 2 * (3 / 20 : ℝ) ^ 4 * ((2 : ℝ) ^ j * ((3 / 20 : ℝ) ^ 2) ^ j) := by ring
        _ = 2 * (3 / 20 : ℝ) ^ 4 * (9 / 200 : ℝ) ^ j := by rw [h1]
    calc
      (∑ S₁ ∈ Qj.powerset.filter (fun S => ¬ chi P R S ∧ jBad P R S = j),
          (-1 : ℝ) ^ S₁.card * ∏ p ∈ S₁, (p : ℝ)⁻¹) * V (P \ QSet P R j)
        ≤ (2 * (3 / 20 : ℝ) ^ (2 * j + 4)) * V (P \ QSet P R j) := by gcongr
      _ = ((2 * (3 / 20 : ℝ) ^ (2 * j + 4)) * (V (QSet P R j))⁻¹) *
            (V (QSet P R j) * V (P \ QSet P R j)) := by
          have hne : V (QSet P R j) ≠ 0 := hVQ_pos.ne'
          rw [← mul_assoc, inv_mul_cancel_right₀ hne, mul_assoc]
      _ = ((V (QSet P R j))⁻¹ * (2 * (3 / 20 : ℝ) ^ (2 * j + 4))) * V P := by
          rw [← hVP_eq]; ring
      _ ≤ ((2 : ℝ) ^ j * (2 * (3 / 20 : ℝ) ^ (2 * j + 4))) * V P := by
          gcongr
          exact (hV_pos _ Subset.rfl).le
      _ = (2 * (3 / 20 : ℝ) ^ 4 * (9 / 200 : ℝ) ^ j) * V P := by rw [h2j_eq]
  have hsum_fiber : ∑ j ∈ Icc 1 R,
      ∑ S ∈ (P.powerset.filter (fun S => ¬ chi P R S)).filter (fun S => jBad P R S = j),
          (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹ ≤
      ∑ j ∈ Icc 1 R, (2 * (3 / 20 : ℝ) ^ 4 * (9 / 200 : ℝ) ^ j) * V P := sum_le_sum hfiber
  refine hsum_fiber.trans ?_
  rw [← sum_mul]
  have hVP_nn : 0 ≤ V P := (hV_pos _ Subset.rfl).le
  gcongr
  rw [← mul_sum]
  have hsubIcc : ∑ j ∈ Icc 1 R, (9 / 200 : ℝ) ^ j ≤ ∑ j ∈ range (R + 1), (9 / 200 : ℝ) ^ j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (by rw [mem_Icc] at hj; omega))
      (fun _ _ _ => by positivity)
  have hgeomR : ∑ j ∈ range (R + 1), (9 / 200 : ℝ) ^ j ≤ 200 / 191 := by
    rw [geom_sum_eq (by norm_num)]
    have hnn : (0 : ℝ) ≤ (9 / 200 : ℝ) ^ (R + 1) := by positivity
    have heq : ((9 / 200 : ℝ) ^ (R + 1) - 1) / ((9 / 200 : ℝ) - 1) =
        (200 / 191 : ℝ) * (1 - (9 / 200 : ℝ) ^ (R + 1)) := by ring
    linarith
  calc
    2 * (3 / 20 : ℝ) ^ 4 * ∑ j ∈ Icc 1 R, (9 / 200 : ℝ) ^ j
      ≤ 2 * (3 / 20 : ℝ) ^ 4 * (200 / 191) := by gcongr; exact hsubIcc.trans hgeomR
    _ ≤ 1 / 2 := by norm_num

private lemma sum_by_parts_bound (R : ℕ) (hR : 1 ≤ R) (u c : ℕ → ℕ)
    (hc : AntitoneOn c (Icc 1 R))
    (hu : ∀ j ∈ Icc 1 R, (∑ l ∈ Icc 1 j, u l) ≤ 2 * j + 3) :
    ∑ j ∈ Icc 1 R, u j * c j ≤ 5 * c 1 + 2 * ∑ j ∈ Icc 2 R, c j := by
  induction R, hR using Nat.le_induction generalizing c with
  | base =>
    have h1 := hu 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simp only [Icc_self, sum_singleton] at h1 ⊢
    have hIcc : Icc 2 1 = ∅ := Icc_eq_empty (by omega)
    rw [hIcc, sum_empty]
    nlinarith
  | succ R hR ih =>
    have hIcc_succ : Icc 1 (R + 1) = insert (R + 1) (Icc 1 R) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : R + 1 ∉ Icc 1 R := by simp
    rw [hIcc_succ, sum_insert hnot]
    let c' : ℕ → ℕ := fun j => c j - c (R + 1)
    have hc' : AntitoneOn c' (Icc 1 R) := by
      intro x hx y hy hxy
      exact Nat.sub_le_sub_right (hc (mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans (Nat.le_succ _)⟩)
        (mem_Icc.mpr ⟨(mem_Icc.mp hy).1, (mem_Icc.mp hy).2.trans (Nat.le_succ _)⟩) hxy) _
    have hc_ge : ∀ j ∈ Icc 1 R, c (R + 1) ≤ c j := by
      intro j hj
      exact hc (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩)
        (mem_Icc.mpr ⟨by omega, le_rfl⟩) ((mem_Icc.mp hj).2.trans (Nat.le_succ _))
    have hsplit : ∑ j ∈ Icc 1 R, u j * c j =
        (∑ j ∈ Icc 1 R, u j * c' j) + (∑ j ∈ Icc 1 R, u j) * c (R + 1) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hge := hc_ge j hj
      simp only [c']
      zify [hge]
      ring
    have hih := ih c' hc' (fun j hj => hu j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩))
    have huR1 := hu (R + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hIcc_succ, sum_insert hnot] at huR1
    have hsum_eq : ∑ j ∈ Icc 1 R, u j * c j + u (R + 1) * c (R + 1) =
        (∑ j ∈ Icc 1 R, u j * c' j) + (u (R + 1) + ∑ j ∈ Icc 1 R, u j) * c (R + 1) := by
      rw [hsplit]; ring
    have hc1 := hc_ge 1 (mem_Icc.mpr ⟨le_rfl, hR⟩)
    have hc2_sum : (∑ j ∈ Icc 2 R, c' j) + (R - 1) * c (R + 1) = ∑ j ∈ Icc 2 R, c j := by
      have hcard : (Icc 2 R).card = R - 1 := by rw [Nat.card_Icc]; omega
      rw [← hcard, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj1 : j ∈ Icc 1 R := mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩
      exact Nat.sub_add_cancel (hc_ge j hj1)
    have hIcc2_succ : Icc 2 (R + 1) = insert (R + 1) (Icc 2 R) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot2 : R + 1 ∉ Icc 2 R := by simp
    rw [add_comm (u (R + 1) * c (R + 1)), hsum_eq]
    calc
      (∑ j ∈ Icc 1 R, u j * c' j) + (u (R + 1) + ∑ j ∈ Icc 1 R, u j) * c (R + 1)
        ≤ (5 * c' 1 + 2 * ∑ j ∈ Icc 2 R, c' j) + (2 * (R + 1) + 3) * c (R + 1) := by
          gcongr
      _ = 5 * (c' 1 + c (R + 1)) + 2 * ((∑ j ∈ Icc 2 R, c' j) + (R - 1) * c (R + 1)) +
            2 * c (R + 1) := by
          have : 5 + 2 * (R - 1) + 2 = 2 * (R + 1) + 3 := by omega
          zify [hR]; linarith
      _ = 5 * c 1 + 2 * ∑ j ∈ Icc 2 R, c j + 2 * c (R + 1) := by
          rw [Nat.sub_add_cancel hc1, hc2_sum]
      _ = 5 * c 1 + 2 * ∑ j ∈ Icc 2 (R + 1), c j := by
          rw [hIcc2_succ, sum_insert hnot2]; ring

private lemma find_aSeq_interval (p R : ℕ) (hlo : 2 ^ aSeq 0 ≤ p) (hhi : p < 2 ^ aSeq R) :
    ∃ n < R, 2 ^ aSeq n ≤ p ∧ p < 2 ^ aSeq (n + 1) := by
  induction R with
  | zero => exact absurd hlo (not_le_of_gt hhi)
  | succ R ih =>
    by_cases h : 2 ^ aSeq R ≤ p
    · exact ⟨R, Nat.lt_succ_self R, h, hhi⟩
    · obtain ⟨n, hn, h1, h2⟩ := ih (lt_of_not_ge h)
      exact ⟨n, Nat.lt_succ_of_lt hn, h1, h2⟩

private lemma remainder_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (R Y y0 cSmall : ℕ)
    (hy0 : y0 = 2 ^ 200) (hcSmall : primorial y0 ≤ cSmall)
    (hY_pos : 1 ≤ Y)
    (hPR : ∀ p ∈ P, p < 2 ^ aSeq R)
    (hR_min : R = 0 ∨ 2 ^ aSeq (R - 1) ≤ Y) :
    (P.powerset.filter (chi P R)).card ≤ cSmall * Y ^ 170 := by
  let dProd : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hinj : Set.InjOn dProd (P.powerset.filter (chi P R) : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [mem_coe, mem_filter, mem_powerset] at hS₁ hS₂
    have hp1 : (dProd S₁).primeFactors = S₁ :=
      Nat.primeFactors_prod fun p hp => hP p (hS₁.1 hp)
    have hp2 : (dProd S₂).primeFactors = S₂ :=
      Nat.primeFactors_prod fun p hp => hP p (hS₂.1 hp)
    rw [← hp1, ← hp2, heq]
  have hmem : ∀ S ∈ P.powerset.filter (chi P R),
      dProd S ∈ Icc 1 (cSmall * Y ^ 170) := by
    intro S hS
    simp only [mem_filter, mem_powerset] at hS
    rcases hS with ⟨hSP, hchi⟩
    rw [mem_Icc]
    refine ⟨prod_pos fun p hp => (hP p (hSP hp)).pos, ?_⟩
    have hsplitS : S = (S \ QSet P R R) ∪ (S ∩ QSet P R R) := by
      ext p; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hdisjS : Disjoint (S \ QSet P R R) (S ∩ QSet P R R) := by
      rw [disjoint_left]; intro p h1 h2; simp only [mem_sdiff, mem_inter] at h1 h2; exact h1.2 h2.2
    have hd_mul : dProd S = dProd (S \ QSet P R R) * dProd (S ∩ QSet P R R) := by
      conv_lhs => rw [hsplitS, show dProd ((S \ QSet P R R) ∪ (S ∩ QSet P R R)) =
        ∏ p ∈ (S \ QSet P R R) ∪ (S ∩ QSet P R R), p from rfl, prod_union hdisjS]
    rw [hd_mul]
    have hsmall : dProd (S \ QSet P R R) ≤ cSmall := by
      have hdvd : dProd (S \ QSet P R R) ∣ primorial y0 := by
        refine Finset.prod_primes_dvd _ (fun p hp => (hP p (hSP (mem_sdiff.mp hp).1)).prime) fun p hp => ?_
        rw [mem_sdiff] at hp
        have hp_lt := hPR p (hSP hp.1)
        have hnotQ : ¬ 2 ^ aSeq 0 ≤ p := by
          intro hle
          exact hp.2 (mem_filter.mpr ⟨hSP hp.1, by simp [hle, hp_lt]⟩)
        have hle200 : p ≤ y0 := by
          rw [hy0]
          have ha0 : aSeq 0 = 200 := rfl
          exact (lt_of_not_ge (ha0 ▸ hnotQ)).le
        exact (hP p (hSP hp.1)).dvd_primorial_iff.mpr hle200
      exact (Nat.le_of_dvd (primorial_pos _) hdvd).trans hcSmall
    have hbig : dProd (S ∩ QSet P R R) ≤ Y ^ 170 := by
      by_cases hR0 : R = 0
      · subst hR0; simp [QSet_zero, dProd]; exact Nat.one_le_pow _ _ hY_pos
      · have hY : 2 ^ aSeq (R - 1) ≤ Y := hR_min.resolve_left hR0
        have hR1' : 1 ≤ R := Nat.pos_of_ne_zero hR0
        have hQ_biUnion : QSet P R R = (Icc 1 R).biUnion (PBlock P R) := by
          ext p
          simp only [QSet, mem_biUnion, mem_Icc, PBlock, mem_filter]
          constructor
          · rintro ⟨hpP, hlo, hhi⟩
            have hlo' : 2 ^ aSeq 0 ≤ p := by rwa [show R - R = 0 by omega] at hlo
            obtain ⟨n, hnR, hn1, hn2⟩ := find_aSeq_interval p R hlo' hhi
            have he1 : R - (R - n) = n := by omega
            have he2 : R - (R - n) + 1 = n + 1 := by omega
            refine ⟨R - n, ⟨by omega, by omega⟩, hpP, ?_, ?_⟩
            · rwa [he1]
            · rwa [he2]
          · rintro ⟨j, ⟨hj1, hjR⟩, hpP, hlo, hhi⟩
            refine ⟨hpP, le_trans ?_ hlo, lt_of_lt_of_le hhi ?_⟩
            · exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))
            · exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))
        have hP_pw : ((Icc 1 R : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => S ∩ PBlock P R j) := by
          intro j₁ hj₁ j₂ hj₂ hne
          rw [Function.onFun, disjoint_left]
          intro p hp1 hp2
          simp only [mem_inter, PBlock, mem_filter] at hp1 hp2
          have hj₁m := mem_Icc.mp hj₁
          have hj₂m := mem_Icc.mp hj₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : aSeq (R - j₂ + 1) ≤ aSeq (R - j₁) := aSeq_strictMono.monotone (by omega)
            have h2 : 2 ^ aSeq (R - j₂ + 1) ≤ 2 ^ aSeq (R - j₁) := Nat.pow_le_pow_right (by norm_num) h1
            exact not_le_of_gt (lt_of_lt_of_le hp2.2.2.2 h2) hp1.2.2.1
          · have h1 : aSeq (R - j₁ + 1) ≤ aSeq (R - j₂) := aSeq_strictMono.monotone (by omega)
            have h2 : 2 ^ aSeq (R - j₁ + 1) ≤ 2 ^ aSeq (R - j₂) := Nat.pow_le_pow_right (by norm_num) h1
            exact not_le_of_gt (lt_of_lt_of_le hp1.2.2.2 h2) hp2.2.2.1
        have hS_eq : S ∩ QSet P R R = (Icc 1 R).biUnion (fun j => S ∩ PBlock P R j) := by
          rw [hQ_biUnion, inter_biUnion]
        have hprod_eq : dProd (S ∩ QSet P R R) = ∏ j ∈ Icc 1 R, dProd (S ∩ PBlock P R j) := by
          dsimp [dProd]
          rw [hS_eq, prod_biUnion hP_pw]
        have hpow_sum : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
            2 ^ (∑ j ∈ s, g j) = ∏ j ∈ s, 2 ^ g j := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, pow_add, ih]
        have hprod_le : dProd (S ∩ QSet P R R) ≤
            2 ^ (∑ j ∈ Icc 1 R, (S ∩ PBlock P R j).card * aSeq (R - j + 1)) := by
          rw [hprod_eq, hpow_sum]
          refine prod_le_prod' fun j _ => ?_
          calc
            dProd (S ∩ PBlock P R j)
              ≤ ∏ _p ∈ S ∩ PBlock P R j, 2 ^ aSeq (R - j + 1) := by
                refine prod_le_prod' fun p hp => ?_
                exact ((mem_filter.mp (mem_inter.mp hp).2).2.2).le
            _ = (2 ^ aSeq (R - j + 1)) ^ (S ∩ PBlock P R j).card := by
                rw [prod_const]
            _ = 2 ^ ((S ∩ PBlock P R j).card * aSeq (R - j + 1)) := by
                rw [← pow_mul, mul_comm]
        have hu_le : ∀ j ∈ Icc 1 R, (∑ l ∈ Icc 1 j, (S ∩ PBlock P R l).card) ≤ 2 * j + 3 := by
          intro j hj
          have hj_mem := mem_Icc.mp hj
          have hP_pw_j : ((Icc 1 j : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun l => S ∩ PBlock P R l) :=
            hP_pw.subset (fun l hl => mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans hj_mem.2⟩)
          have hQj_eq : S ∩ QSet P R j = (Icc 1 j).biUnion (fun l => S ∩ PBlock P R l) := by
            ext p
            simp only [mem_inter, QSet, mem_filter, mem_biUnion, mem_Icc, PBlock]
            constructor
            · rintro ⟨hpS, hpP, hlo, hhi⟩
              have hex : ∃ l ∈ Icc 1 j, 2 ^ aSeq (R - l) ≤ p ∧ p < 2 ^ aSeq (R - l + 1) := by
                have hp_mem : p ∈ QSet P R R := mem_filter.mpr ⟨hpP, le_trans (Nat.pow_le_pow_right (by norm_num)
                  (aSeq_strictMono.monotone (by omega))) hlo, hhi⟩
                rw [hQ_biUnion, mem_biUnion] at hp_mem
                obtain ⟨l, hl, hlp⟩ := hp_mem
                simp only [mem_Icc, PBlock, mem_filter] at hl hlp
                refine ⟨l, mem_Icc.mpr ⟨hl.1, ?_⟩, hlp.2⟩
                by_contra! hgt
                have h1 : aSeq (R - l + 1) ≤ aSeq (R - j) := aSeq_strictMono.monotone (by omega)
                have h2 : 2 ^ aSeq (R - l + 1) ≤ 2 ^ aSeq (R - j) := Nat.pow_le_pow_right (by norm_num) h1
                exact not_le_of_gt (lt_of_lt_of_le hlp.2.2 h2) hlo
              obtain ⟨l, hl, h1, h2⟩ := hex
              exact ⟨l, mem_Icc.mp hl, hpS, hpP, h1, h2⟩
            · rintro ⟨l, ⟨hl1, hlj⟩, hpS, hpP, h1, h2⟩
              refine ⟨hpS, hpP, le_trans ?_ h1, lt_of_lt_of_le h2 ?_⟩
              · exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))
              · exact Nat.pow_le_pow_right (by norm_num) (aSeq_strictMono.monotone (by omega))
          rw [← card_biUnion hP_pw_j, ← hQj_eq]
          exact hchi j hj
        have hc_anti : AntitoneOn (fun j => aSeq (R - j + 1)) (Icc 1 R) := by
          intro j₁ hj₁ j₂ hj₂ h12
          simp only [mem_coe, mem_Icc] at hj₁ hj₂
          exact aSeq_strictMono.monotone (by omega)
        have hsum_parts := sum_by_parts_bound R hR1' (fun j => (S ∩ PBlock P R j).card)
          (fun j => aSeq (R - j + 1)) hc_anti hu_le
        have hR_sub : R - 1 + 1 = R := Nat.sub_add_cancel hR1'
        have hIcc_sum : ∑ j ∈ Icc 2 R, aSeq (R - j + 1) = ∑ u ∈ Ico 1 R, aSeq u := by
          refine sum_bij (fun j _ => R - j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Icc] at hj; rw [mem_Ico]; omega
          · intro j1 hj1 j2 hj2 heq; rw [mem_Icc] at hj1 hj2; omega
          · intro u hu; rw [mem_Ico] at hu; exact ⟨R - u + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rfl
        rw [hR_sub, hIcc_sum] at hsum_parts
        have htail := hsum_parts.trans (aSeq_tail_bound R hR1')
        calc
          dProd (S ∩ QSet P R R)
            ≤ 2 ^ (∑ j ∈ Icc 1 R, (S ∩ PBlock P R j).card * aSeq (R - j + 1)) := hprod_le
          _ ≤ 2 ^ (170 * aSeq (R - 1)) := Nat.pow_le_pow_right (by norm_num) htail
          _ = (2 ^ aSeq (R - 1)) ^ 170 := by rw [← pow_mul, mul_comm]
          _ ≤ Y ^ 170 := Nat.pow_le_pow_left hY 170
    exact Nat.mul_le_mul hsmall hbig
  exact (card_le_card_of_injOn dProd hmem hinj).trans (by
    rw [Nat.card_Icc, Nat.add_sub_cancel])

/-! ## Step 5: Prime covering bound and reduction from arithmetic progressions -/

private lemma prod_one_sub_prime_ge (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1 / ((P.card : ℝ) + 1)) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  have hmain : ∀ n (P : Finset ℕ), P.card = n → (∀ p ∈ P, p.Prime) →
      (1 / ((n : ℝ) + 1)) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro P hcard _
      rw [card_eq_zero.mp hcard]
      norm_num
    | succ n ih =>
      intro P hcard hP
      have hne : P.Nonempty := card_pos.mp (by omega)
      set p_max := P.max' hne
      have hp_mem : p_max ∈ P := max'_mem P hne
      have hp_prime := hP p_max hp_mem
      have hcard' : (P.erase p_max).card = n := by rw [card_erase_of_mem hp_mem, hcard]; omega
      have hP' : ∀ q ∈ P.erase p_max, q.Prime := fun q hq => hP q (erase_subset _ _ hq)
      have hIH := ih (P.erase p_max) hcard' hP'
      have hp_ge_card : n + 2 ≤ p_max := by
        have hsub : P ⊆ Icc 2 p_max := fun q hq => mem_Icc.mpr ⟨(hP q hq).two_le, le_max' P q hq⟩
        have hcard_le := card_le_card hsub
        rw [Nat.card_Icc, hcard] at hcard_le
        omega
      have hterm : (n + 1 : ℝ) / (n + 2 : ℝ) ≤ 1 - (p_max : ℝ)⁻¹ := by
        have hpR : (n + 2 : ℝ) ≤ p_max := by exact_mod_cast hp_ge_card
        have hp_pos : (0 : ℝ) < p_max := by exact_mod_cast hp_prime.pos
        have hinv : (p_max : ℝ)⁻¹ ≤ ((n + 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hpR
        rw [div_le_iff₀ (by positivity)]
        have : ((n + 2 : ℝ))⁻¹ * (n + 2 : ℝ) = 1 := by field_simp
        nlinarith
      rw [← insert_erase hp_mem, prod_insert (notMem_erase p_max P)]
      have h1 : 0 ≤ 1 - (p_max : ℝ)⁻¹ := by
        have : (p_max : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp_prime.two_le)
        linarith
      have h2 : 0 ≤ ∏ q ∈ P.erase p_max, (1 - (q : ℝ)⁻¹) := by
        refine prod_nonneg fun q hq => ?_
        have hq2 := (hP' q hq).two_le
        have : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
        linarith
      calc
        1 / ((n + 1 : ℕ) + 1 : ℝ)
          = (1 / ((n : ℝ) + 1)) * ((n + 1 : ℝ) / (n + 2 : ℝ)) := by
            push_cast; field_simp; ring
        _ ≤ (∏ q ∈ P.erase p_max, (1 - (q : ℝ)⁻¹)) * (1 - (p_max : ℝ)⁻¹) := by
            gcongr
        _ = (1 - (p_max : ℝ)⁻¹) * ∏ q ∈ P.erase p_max, (1 - (q : ℝ)⁻¹) := by ring
  exact hmain P.card P rfl hP

private lemma residue_filter_card_le (m p : ℕ) (hp : 1 ≤ p) (r : ℤ) :
    (((range m).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - r)).card : ℝ) ≤ (m : ℝ) / p + 1 := by
  set F := (range m).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - r)
  by_cases hF : F.Nonempty
  · set i₀ := F.min' hF
    have hi₀_mem := min'_mem F hF
    have hi₀_dvd : (p : ℤ) ∣ (i₀ : ℤ) - r := (mem_filter.mp hi₀_mem).2
    have hi₀_lt : i₀ < m := mem_range.mp (mem_filter.mp hi₀_mem).1
    have hinj : ∀ i ∈ F, ∃ t : ℕ, t < m / p + 1 ∧ i = i₀ + p * t := by
      intro i hi
      have hi_mem := mem_filter.mp hi
      have hi_lt := mem_range.mp hi_mem.1
      have hi_le : i₀ ≤ i := min'_le F i hi
      have hdvdZ : (p : ℤ) ∣ (i : ℤ) - (i₀ : ℤ) := by
        have := dvd_sub hi_mem.2 hi₀_dvd
        simpa [sub_sub_sub_cancel_right] using this
      have hdvdN : p ∣ i - i₀ := by
        rw [← Int.natCast_dvd_natCast]
        convert hdvdZ using 1
        omega
      rcases hdvdN with ⟨t, ht⟩
      refine ⟨t, ?_, by omega⟩
      have hpt : p * t < m := by omega
      have : p * t < p * (m / p + 1) := lt_of_lt_of_le hpt (by
        have := Nat.lt_mul_div_succ m hp; omega)
      exact Nat.lt_of_mul_lt_mul_left this
    have hcard_le : F.card ≤ m / p + 1 := by
      have hsub : F ⊆ (range (m / p + 1)).image (fun t => i₀ + p * t) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := hinj i hi
        exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by simp))
    have hdiv : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / p := by
      rw [le_div_iff₀ (by exact_mod_cast hp)]
      exact_mod_cast Nat.div_mul_le_self m p
    have h1 : (F.card : ℝ) ≤ ((m / p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at h1
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    simp; positivity

private lemma residue_filter_card_approx (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (r : ℕ → ℤ) :
    |(((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ) -
      (m : ℝ) / (∏ p ∈ S, p : ℕ)| ≤ 1 := by
  set d := ∏ p ∈ S, p
  have hex : ∃ x₀ : ℤ, ∀ p ∈ S, (p : ℤ) ∣ x₀ - r p := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a S ha ih =>
      have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
      obtain ⟨x₁, hx₁⟩ := ih hS'
      have ha_prime := hS a (mem_insert_self a S)
      have hcop : Nat.Coprime a (∏ p ∈ S, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_prime (hS' p hp)).mpr (fun h => ha (h ▸ hp))
      let M := (∏ p ∈ S, p : ℕ)
      let x₀ : ℤ := x₁ + (r a - x₁) * (M : ℤ) * Int.gcdB a M
      have hbez := Int.gcd_eq_gcd_ab a M
      have hgcd : Int.gcd (a : ℤ) (M : ℤ) = 1 := by simpa using hcop
      rw [hgcd] at hbez
      refine ⟨x₀, fun p hp => ?_⟩
      rcases mem_insert.mp hp with hp_eq | hpS
      · rw [hp_eq]
        have : x₀ - r a = (r a - x₁) * (-(a : ℤ) * Int.gcdA a M) := by
          simp only [x₀]
          linear_combination -(r a - x₁) * hbez
        rw [this]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _) _
      · have hdvdM : (p : ℤ) ∣ (M : ℤ) := by
          exact_mod_cast dvd_prod_of_mem id hpS
        have : x₀ - r p = (x₁ - r p) + (r a - x₁) * (M : ℤ) * Int.gcdB a M := by
          simp only [x₀]; ring
        rw [this]
        exact dvd_add (hx₁ p hpS) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvdM _) _)
  have hd_pos : 0 < d := prod_pos fun p hp => (hS p hp).pos
  obtain ⟨x₀, hx₀⟩ := hex
  have hiff : ∀ i : ℕ, (∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p) ↔ (d : ℤ) ∣ (i : ℤ) - x₀ := by
    intro i
    have h1 : (∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p) ↔ (∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - x₀) := by
      refine forall₂_congr fun p hp => ?_
      have := hx₀ p hp
      constructor
      · intro h
        have hsub : (i : ℤ) - r p - (x₀ - r p) = (i : ℤ) - x₀ := by ring
        rw [← hsub]
        exact dvd_sub h this
      · intro h
        have hadd : (i : ℤ) - x₀ + (x₀ - r p) = (i : ℤ) - r p := by ring
        rw [← hadd]
        exact dvd_add h this
    rw [h1]
    constructor
    · intro hp_dvd
      have hN : d ∣ ((i : ℤ) - x₀).natAbs := by
        refine Finset.prod_primes_dvd _ (fun p hp => (hS p hp).prime) fun p hp => ?_
        rw [← Int.natCast_dvd]
        exact hp_dvd p hp
      exact Int.natCast_dvd.mpr hN
    · intro hd_dvd p hp
      exact dvd_trans (by exact_mod_cast dvd_prod_of_mem id hp) hd_dvd
  have hF_eq : (range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p) =
      (range m).filter (fun i : ℕ => (d : ℤ) ∣ (i : ℤ) - x₀) := by
    ext i; simp only [mem_filter]; exact and_congr_right fun _ => hiff i
  rw [hF_eq]
  set F := (range m).filter (fun i : ℕ => (d : ℤ) ∣ (i : ℤ) - x₀)
  set q := m / d
  have hlo : q ≤ F.card := by
    let r₀ := Int.natMod x₀ d
    have hr₀_lt : r₀ < d := by
      have hposZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      have h := Int.emod_lt_of_pos x₀ hposZ
      have hnn := Int.emod_nonneg x₀ hposZ.ne'
      simp only [r₀, Int.natMod]
      omega
    have hr₀_dvd : (d : ℤ) ∣ (r₀ : ℤ) - x₀ := by
      have hposZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      simp only [r₀, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg x₀ hposZ.ne')]
      rw [Int.emod_def]
      refine ⟨-(x₀ / d), by ring⟩
    have hsub : (range q).image (fun j => j * d + r₀) ⊆ F := by
      intro i hi
      rw [mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [mem_range] at hj
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · have hqd : q * d ≤ m := Nat.div_mul_le_self m d
        have : j * d + d ≤ q * d := by nlinarith
        omega
      · have : ((j * d + r₀ : ℕ) : ℤ) - x₀ = (j : ℤ) * d + ((r₀ : ℤ) - x₀) := by push_cast; ring
        rw [this]
        exact dvd_add (dvd_mul_left _ _) hr₀_dvd
    have hinj' : Function.Injective (fun j => j * d + r₀) := by
      intro j₁ j₂ heq
      have h1 : j₁ * d = j₂ * d := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_right hd_pos h1
    simpa [card_image_of_injective _ hinj'] using card_le_card hsub
  have hhi : (F.card : ℝ) ≤ (m : ℝ) / d + 1 := residue_filter_card_le m d hd_pos x₀
  have hloR : (m : ℝ) / d - 1 ≤ (F.card : ℝ) := by
    have hqR : (m : ℝ) / d - 1 < q := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hd_pos)]
      have hlt : m < (q + 1) * d := by
        simpa [q, mul_comm] using Nat.lt_mul_div_succ m hd_pos
      exact_mod_cast hlt
    have hqF : (q : ℝ) ≤ F.card := by exact_mod_cast hlo
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma prime_cover_bound (k y0 cSmall : ℕ)
    (hy0 : y0 = 2 ^ 200) (hcSmall : primorial y0 ≤ cSmall)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcard : P.card ≤ k) (r : ℕ → ℤ) (m : ℕ)
    (hcov : ∀ i < m, ∃ p ∈ P, (p : ℤ) ∣ (i : ℤ) - r p) :
    m ≤ 4 * (k + 1) * (cSmall * (4 * (k + 1) ^ 2 + y0) ^ 170 + k) := by
  have hy0_pos : 0 < y0 := by rw [hy0]; positivity
  set Y := max (4 * (k + 1) ^ 2) y0
  have hY_ge1 : 4 * (k + 1) ^ 2 ≤ Y := le_max_left _ _
  have hY_ge2 : y0 ≤ Y := le_max_right _ _
  have hY_le : Y ≤ 4 * (k + 1) ^ 2 + y0 := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  set P_small := P.filter (fun p => p ≤ Y)
  set P_big := P.filter (fun p => Y < p)
  have hP_small : ∀ p ∈ P_small, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hP_small_le : P_small.card ≤ k := (card_le_card (filter_subset _ _)).trans hcard
  have hexR : ∃ R : ℕ, Y < 2 ^ aSeq R := by
    refine ⟨Y + 1, ?_⟩
    have ha : Y + 1 ≤ aSeq (Y + 1) := by
      have : ∀ n, n ≤ aSeq n := fun n => by
        induction n with
        | zero => simp [aSeq]
        | succ n ih => have := aSeq_lt n; omega
      exact this (Y + 1)
    have h2 : Y < 2 ^ Y := Nat.lt_pow_self (by norm_num : 1 < 2)
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  let R := Nat.find hexR
  have hR_lt : Y < 2 ^ aSeq R := Nat.find_spec hexR
  have hR_min : R = 0 ∨ 2 ^ aSeq (R - 1) ≤ Y := by
    by_cases h0 : R = 0
    · exact Or.inl h0
    · right
      have := Nat.find_min hexR (show R - 1 < R by omega)
      omega
  have hPs_lt : ∀ p ∈ P_small, p < 2 ^ aSeq R := fun p hp =>
    lt_of_le_of_lt (mem_filter.mp hp).2 hR_lt
  set U := (range m).filter (fun i : ℕ => ∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p)
  have hU_sub : U ⊆ P_big.biUnion (fun p => (range m).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - r p)) := by
    intro i hi
    simp only [U, mem_filter, mem_range] at hi
    obtain ⟨p, hpP, hpdvd⟩ := hcov i hi.1
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpP, ?_⟩, mem_filter.mpr ⟨mem_range.mpr hi.1, hpdvd⟩⟩
    by_contra! hle
    exact hi.2 p (mem_filter.mpr ⟨hpP, hle⟩) hpdvd
  have hU_upper : (U.card : ℝ) ≤ (m : ℝ) / (4 * ((k : ℝ) + 1)) + k := by
    calc
      (U.card : ℝ)
        ≤ ((P_big.biUnion (fun p => (range m).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - r p))).card : ℝ) := by
          exact_mod_cast card_le_card hU_sub
      _ ≤ ∑ p ∈ P_big, (((range m).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ P_big, ((m : ℝ) / p + 1) :=
          sum_le_sum fun p hp => residue_filter_card_le m p (hP p (mem_filter.mp hp).1).pos (r p)
      _ ≤ ∑ _p ∈ P_big, ((m : ℝ) / Y + 1) := by
          refine sum_le_sum fun p hp => ?_
          have hpY : (Y : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.le
          have hYpos : (0 : ℝ) < Y := by exact_mod_cast (lt_of_lt_of_le hy0_pos hY_ge2)
          gcongr
      _ = (P_big.card : ℝ) * ((m : ℝ) / Y + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((m : ℝ) / Y + 1) := by
          gcongr; exact_mod_cast (card_le_card (filter_subset _ _)).trans hcard
      _ = (k : ℝ) * (m : ℝ) / Y + k := by ring
      _ ≤ (k : ℝ) * (m : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) + k := by
          have hY1R : (4 * ((k : ℝ) + 1) ^ 2) ≤ Y := by exact_mod_cast hY_ge1
          gcongr
      _ ≤ (m : ℝ) / (4 * ((k : ℝ) + 1)) + k := by
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1 : (k : ℝ) * (m : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) ≤ (m : ℝ) / (4 * ((k : ℝ) + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
            nlinarith
          linarith
  have hU_sieve : (m : ℝ) / (2 * ((k : ℝ) + 1)) - (cSmall * Y ^ 170 : ℕ) ≤ (U.card : ℝ) := by
    have hU_sum : (U.card : ℝ) =
        ∑ i ∈ range m, (if ∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p then (1 : ℝ) else 0) := by
      rw [sum_boole]
    have h_ind : ∀ i ∈ range m,
        ∑ S ∈ P_small.powerset.filter (chi P_small R),
          (if ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p then (-1 : ℝ) ^ S.card else 0) ≤
        if ∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p then (1 : ℝ) else 0 := by
      intro i _
      set T := P_small.filter (fun p : ℕ => (p : ℤ) ∣ (i : ℤ) - r p)
      have hT_sub : T ⊆ P_small := filter_subset _ _
      have h_eq1 : ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (if ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p then (-1 : ℝ) ^ S.card else 0) =
          ∑ S ∈ T.powerset.filter (chi P_small R), (-1 : ℝ) ^ S.card := by
        rw [← sum_filter]
        refine sum_congr (by
          ext S
          simp only [T, mem_filter, mem_powerset]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨fun p hp => mem_filter.mpr ⟨h1 hp, h3 p hp⟩, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨fun p hp => (mem_filter.mp (h1 hp)).1, h2⟩,
              fun p hp => (mem_filter.mp (h1 hp)).2⟩) fun _ _ => rfl
      have h_eq2 : (if ∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p then (1 : ℝ) else 0) =
          (if T = ∅ then (1 : ℝ) else 0) := by
        have hiffT : (∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p) ↔ T = ∅ := by
          simp [T, eq_empty_iff_forall_notMem]
        simp [hiffT]
      rw [h_eq1, h_eq2]
      exact brun_comb_le P_small T hT_sub R
    have hsum_le : ∑ S ∈ P_small.powerset.filter (chi P_small R),
          (-1 : ℝ) ^ S.card *
            (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ) ≤
        (U.card : ℝ) := by
      rw [hU_sum]
      calc
        ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card *
              (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ)
          = ∑ S ∈ P_small.powerset.filter (chi P_small R),
              ∑ i ∈ range m, (if ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p then (-1 : ℝ) ^ S.card else 0) := by
            refine sum_congr rfl fun S _ => ?_
            rw [← sum_boole, mul_sum]
            refine sum_congr rfl fun i _ => by
              by_cases h : ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p <;> simp [h]
        _ = ∑ i ∈ range m, ∑ S ∈ P_small.powerset.filter (chi P_small R),
              (if ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p then (-1 : ℝ) ^ S.card else 0) := sum_comm
        _ ≤ ∑ i ∈ range m, (if ∀ p ∈ P_small, ¬ (p : ℤ) ∣ (i : ℤ) - r p then (1 : ℝ) else 0) :=
            sum_le_sum h_ind
    have herr_approx :
        ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ)) -
          (cSmall * Y ^ 170 : ℕ) ≤
        ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card *
              (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ) := by
      have hdiff : ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ) -
              (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ)) ≤
          ((P_small.powerset.filter (chi P_small R)).card : ℝ) := by
        calc
          _ ≤ ∑ S ∈ P_small.powerset.filter (chi P_small R), (1 : ℝ) := by
              refine sum_le_sum fun S hS => ?_
              have hS_sub : S ⊆ P_small := mem_powerset.mp (mem_filter.mp hS).1
              have happrox := residue_filter_card_approx m S (fun p hp => hP_small p (hS_sub hp)) r
              have habs : |(-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ) -
                  (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ))| ≤ 1 := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
                exact happrox
              exact (le_abs_self _).trans habs
          _ = ((P_small.powerset.filter (chi P_small R)).card : ℝ) := by simp
      have hrem : ((P_small.powerset.filter (chi P_small R)).card : ℝ) ≤ (cSmall * Y ^ 170 : ℕ) := by
        exact_mod_cast remainder_card_le P_small hP_small R Y y0 cSmall hy0 hcSmall
          (le_trans hy0_pos hY_ge2) hPs_lt hR_min
      have hrew : ∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ) -
              (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ)) =
          (∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ))) -
          (∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card *
              (((range m).filter (fun i : ℕ => ∀ p ∈ S, (p : ℤ) ∣ (i : ℤ) - r p)).card : ℝ)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun _ _ => by ring
      linarith
    have hmain_eq : ∑ S ∈ P_small.powerset.filter (chi P_small R),
          (-1 : ℝ) ^ S.card * ((m : ℝ) / (∏ p ∈ S, p : ℕ)) =
        (m : ℝ) * ∑ S ∈ P_small.powerset.filter (chi P_small R),
          (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [Nat.cast_prod, prod_inv_distrib]
      ring
    have hmain_lb := main_term_lower P_small hP_small R hPs_lt
    have hV_lb := prod_one_sub_prime_ge P_small hP_small
    have hV_lb' : 1 / ((k : ℝ) + 1) ≤ ∏ p ∈ P_small, (1 - (p : ℝ)⁻¹) := by
      have : (P_small.card : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hP_small_le
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((P_small.card : ℝ) + 1) := by gcongr
      exact h1.trans hV_lb
    calc
      (m : ℝ) / (2 * ((k : ℝ) + 1)) - (cSmall * Y ^ 170 : ℕ)
        = (m : ℝ) * ((1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) - (cSmall * Y ^ 170 : ℕ) := by
          field_simp
      _ ≤ (m : ℝ) * ((1 / 2 : ℝ) * ∏ p ∈ P_small, (1 - (p : ℝ)⁻¹)) -
            (cSmall * Y ^ 170 : ℕ) := by gcongr
      _ ≤ (m : ℝ) * (∑ S ∈ P_small.powerset.filter (chi P_small R),
            (-1 : ℝ) ^ S.card * ∏ p ∈ S, (p : ℝ)⁻¹) - (cSmall * Y ^ 170 : ℕ) := by
          gcongr
      _ ≤ (U.card : ℝ) := by linarith [hmain_eq, herr_approx, hsum_le]
  have hhalf : (m : ℝ) / (2 * ((k : ℝ) + 1)) = 2 * ((m : ℝ) / (4 * ((k : ℝ) + 1))) := by
    field_simp
    norm_num
  have hm_real : (m : ℝ) / (4 * ((k : ℝ) + 1)) ≤ (cSmall * Y ^ 170 : ℕ) + (k : ℝ) := by
    linarith
  have hm_nat : m ≤ 4 * (k + 1) * (cSmall * Y ^ 170 + k) := by
    have hm_r : (m : ℝ) ≤ 4 * ((k : ℝ) + 1) * ((cSmall * Y ^ 170 : ℕ) + (k : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hm_real
      linarith
    exact_mod_cast hm_r
  exact hm_nat.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY_le 170)) k))

end OMA.S_mo_507389.Proof

open OMA.S_mo_507389.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_507389.main := by
  obtain ⟨y0, hy0⟩ : ∃ y : ℕ, y = 2 ^ 200 := ⟨2 ^ 200, rfl⟩
  obtain ⟨cSmall, hcSmall⟩ : ∃ c : ℕ, primorial y0 ≤ c := ⟨primorial y0, le_rfl⟩
  refine ⟨Polynomial.C 2 * (Polynomial.C 4 * (Polynomial.X + 1) *
      (Polynomial.C cSmall *
        (Polynomial.C 4 * (Polynomial.X + 1) ^ 2 + Polynomial.C y0) ^ 170 +
      Polynomial.X)) + Polynomial.C 2, ?_⟩
  intro X n d m hcov hndvd
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one]
  set B := 4 * (X.card + 1) * (cSmall * (4 * (X.card + 1) ^ 2 + y0) ^ 170 + X.card)
  by_cases hd0 : d = 0
  · subst hd0
    by_cases hm0 : m = 0
    · subst hm0; exact Nat.zero_le _
    · exfalso
      obtain ⟨x, hxX, hdvd⟩ := hcov ⟨0, Nat.pos_of_ne_zero hm0⟩
      exact hndvd ⟨0, Nat.pos_of_ne_zero hm0⟩ x hxX hdvd (dvd_zero _)
  · classical
    set X_act := X.filter (fun x : ℕ => x ≠ 0 ∧ ¬ (x : ℤ) ∣ d)
    have hprime_ex : ∀ x ∈ X_act, ∃ p : ℕ, p.Prime ∧ p ^ (d.natAbs.factorization p + 1) ∣ x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hndvdN : ¬ x ∣ d.natAbs := fun h => hx.2.2 (Int.natCast_dvd.mpr h)
      have hnot_le : ¬ x.factorization ≤ d.natAbs.factorization := by
        intro hle
        exact hndvdN ((Nat.factorization_le_iff_dvd hx.2.1 (Int.natAbs_ne_zero.mpr hd0)).mp hle)
      rw [Finsupp.le_def] at hnot_le
      push Not at hnot_le
      obtain ⟨p, hp⟩ := hnot_le
      have hp_mem : p ∈ x.primeFactors := Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr (by omega)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      refine ⟨p, hp_prime, ?_⟩
      exact (hp_prime.pow_dvd_iff_le_factorization hx.2.1).mpr hp
    let px : ℕ → ℕ := fun x => if h : x ∈ X_act then (hprime_ex x h).choose else 2
    let P := X_act.image px
    have hP_prime : ∀ p ∈ P, p.Prime := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [px, dif_pos hx]
      exact (hprime_ex x hx).choose_spec.1
    have hP_card : P.card ≤ X.card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    let r₀ : ℕ → ℤ := fun p =>
      if h : ∃ i₀ : ℤ, (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ n + i₀ * d
      then h.choose else 0
    have hcover_nz : ∀ i : Fin m, n + (i.val : ℤ) * d ≠ 0 →
        ∃ p ∈ P, (p : ℤ) ∣ (i.val : ℤ) - r₀ p := by
      intro i hnz
      obtain ⟨x, hxX, hdvd⟩ := hcov i
      have hnd := hndvd i x hxX hdvd
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hnz (zero_dvd_iff.mp hdvd)
      have hx_act : x ∈ X_act := Finset.mem_filter.mpr ⟨hxX, hx0, hnd⟩
      set p := px x
      have hp_mem : p ∈ P := Finset.mem_image.mpr ⟨x, hx_act, rfl⟩
      have hp_spec : p.Prime ∧ p ^ (d.natAbs.factorization p + 1) ∣ x := by
        simpa only [p, px, dif_pos hx_act] using (hprime_ex x hx_act).choose_spec
      have hdvd_i : (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ n + (i.val : ℤ) * d :=
        dvd_trans (by exact_mod_cast hp_spec.2) hdvd
      have hex_i : ∃ i₀ : ℤ, (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ n + i₀ * d := ⟨i.val, hdvd_i⟩
      have hdvd_r : (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ n + r₀ p * d := by
        simpa only [r₀, dif_pos hex_i] using hex_i.choose_spec
      have hdvd_diff : (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ ((i.val : ℤ) - r₀ p) * d := by
        have hsub : (n + (i.val : ℤ) * d) - (n + r₀ p * d) = ((i.val : ℤ) - r₀ p) * d := by ring
        rw [← hsub]
        exact dvd_sub hdvd_i hdvd_r
      refine ⟨p, hp_mem, ?_⟩
      by_cases hzero : (i.val : ℤ) - r₀ p = 0
      · rw [hzero]; exact dvd_zero _
      · refine Int.natCast_dvd.mpr ?_
        have hdvdN : p ^ (d.natAbs.factorization p + 1) ∣ ((i.val : ℤ) - r₀ p).natAbs * d.natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp (by simpa [Int.cast_pow] using hdvd_diff)
        have hle := (hp_spec.1.pow_dvd_iff_le_factorization
          (mul_ne_zero (Int.natAbs_ne_zero.mpr hzero) (Int.natAbs_ne_zero.mpr hd0))).mp hdvdN
        rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hzero) (Int.natAbs_ne_zero.mpr hd0),
          Finsupp.add_apply] at hle
        exact Nat.dvd_of_factorization_pos (by omega)
    by_cases hex0 : ∃ i₀ : Fin m, n + (i₀.val : ℤ) * d = 0
    · obtain ⟨i₀, hi₀⟩ := hex0
      have hneq_nz : ∀ j : Fin m, j ≠ i₀ → n + (j.val : ℤ) * d ≠ 0 := by
        intro j hj heq
        have : ((j.val : ℤ) - (i₀.val : ℤ)) * d = 0 := by linear_combination heq - hi₀
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hj (Fin.ext (by omega))
        · exact hd0 h2
      by_cases hhalf : m / 2 ≤ i₀.val
      · have hm1 : m / 2 ≤ B :=
          OMA.S_mo_507389.Proof.prime_cover_bound X.card y0 cSmall hy0 hcSmall P hP_prime
            hP_card r₀ (m / 2) fun j hj =>
              hcover_nz ⟨j, lt_of_lt_of_le hj (Nat.div_le_self m 2)⟩
                (hneq_nz ⟨j, lt_of_lt_of_le hj (Nat.div_le_self m 2)⟩
                  (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le hj hhalf))))
        have hm_le : m ≤ 2 * (m / 2) + 2 := by omega
        exact hm_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm1) 2)
      · set m' := m - (i₀.val + 1)
        have hm2 : m' ≤ B :=
          OMA.S_mo_507389.Proof.prime_cover_bound X.card y0 cSmall hy0 hcSmall P hP_prime
            hP_card (fun p => r₀ p - (i₀.val + 1 : ℤ)) m' fun j hj => by
            have hj_lt : i₀.val + 1 + j < m := by omega
            obtain ⟨p, hpP, hdvd⟩ := hcover_nz ⟨i₀.val + 1 + j, hj_lt⟩
              (hneq_nz ⟨i₀.val + 1 + j, hj_lt⟩ (Fin.ne_of_val_ne (Nat.ne_of_gt (by dsimp; omega))))
            refine ⟨p, hpP, ?_⟩
            convert hdvd using 1
            push_cast; ring
        have hm_le : m ≤ 2 * m' + 2 := by omega
        exact hm_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm2) 2)
    · push Not at hex0
      have hm_le : m ≤ B :=
        OMA.S_mo_507389.Proof.prime_cover_bound X.card y0 cSmall hy0 hcSmall P hP_prime
          hP_card r₀ m fun j hj => hcover_nz ⟨j, hj⟩ (hex0 ⟨j, hj⟩)
      exact hm_le.trans (Nat.le_trans (Nat.le_mul_of_pos_left B (by norm_num)) (Nat.le_add_right _ _))
