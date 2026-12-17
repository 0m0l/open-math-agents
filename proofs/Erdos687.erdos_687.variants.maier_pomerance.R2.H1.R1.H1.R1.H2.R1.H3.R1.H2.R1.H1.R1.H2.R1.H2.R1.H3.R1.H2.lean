import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Concentration for the small-H residue model

The finite Brun sieve estimates the one- and two-point survival probabilities.
A divisor expansion of the two-point density then bounds the centered second moment.
-/

-- The sieve and Chinese remainder lemmas are from
-- Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.

namespace OMA.SmallResidueModel
open scoped Classical
noncomputable section

theorem squarefree_primeSet_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpprime : p.Prime := hs p (Finset.mem_insert_self p s)
      have hsprime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp]
      apply Nat.squarefree_mul_iff.mpr
      refine ⟨?_, hpprime.squarefree, ih hsprime⟩
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpprime (hsprime q hq)).mpr (by
        intro heq
        exact hp (heq ▸ hq))

namespace BonferroniBlocks

open scoped BigOperators

noncomputable def alternatingChoose (m n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * n.choose r

theorem alternatingChoose_zero (m : ℕ) : alternatingChoose m 0 = 1 := by
  induction m with
  | zero => simp [alternatingChoose]
  | succ m ih =>
      unfold alternatingChoose at *
      rw [Finset.sum_range_succ, ih]
      simp

theorem alternatingChoose_succ (m n : ℕ) :
    alternatingChoose m (n + 1) = (-1 : ℝ) ^ m * n.choose m := by
  unfold alternatingChoose
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))

theorem alternatingChoose_even_nonneg (m n : ℕ) : 0 ≤ alternatingChoose (2 * m) n := by
  cases n with
  | zero => rw [alternatingChoose_zero]; norm_num
  | succ n =>
      rw [alternatingChoose_succ]
      simp only [pow_mul, neg_one_sq, one_pow, one_mul]
      exact Nat.cast_nonneg _

theorem alternatingChoose_bounds (m n : ℕ) :
    alternatingChoose (2 * m + 1) n ≤ (if n = 0 then 1 else 0 : ℝ) ∧
      (if n = 0 then 1 else 0 : ℝ) ≤ alternatingChoose (2 * m) n := by
  cases n with
  | zero => simp only [alternatingChoose_zero, ite_true, le_refl, and_self]
  | succ n =>
      rw [alternatingChoose_succ, alternatingChoose_succ]
      simp only [Nat.succ_ne_zero, ite_false, pow_add, pow_mul, neg_one_sq, one_pow,
        pow_one, one_mul, neg_mul]
      constructor
      · exact neg_nonpos.mpr (Nat.cast_nonneg _)
      · exact Nat.cast_nonneg _

theorem alternatingChoose_gap (m n : ℕ) :
    alternatingChoose (2 * m) n - alternatingChoose (2 * m + 1) n =
      (n.choose (2 * m + 1) : ℝ) := by
  unfold alternatingChoose
  rw [Finset.sum_range_succ (n := 2 * m + 1)]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  ring

noncomputable def hitSet (P : Finset ℕ) (hit : ℕ → Prop) : Finset ℕ := by
  classical
  exact P.filter hit

noncomputable def intersectionValue (T : Finset ℕ) (hit : ℕ → Prop) : ℝ := by
  classical
  exact if ∀ p ∈ T, hit p then 1 else 0

noncomputable def coefficientPolynomial (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r *
    ∑ T ∈ P.powersetCard r, intersectionValue T hit

noncomputable def survives (P : Finset ℕ) (hit : ℕ → Prop) : ℝ := by
  classical
  exact if ∀ p ∈ P, ¬ hit p then 1 else 0

theorem sum_intersectionValue_eq_choose (P : Finset ℕ) (hit : ℕ → Prop) (r : ℕ) :
    (∑ T ∈ P.powersetCard r, intersectionValue T hit) =
      ((hitSet P hit).card.choose r : ℝ) := by
  classical
  have hsets : (P.powersetCard r).filter (fun T => ∀ p ∈ T, hit p) =
      (hitSet P hit).powersetCard r := by
    ext T
    simp only [hitSet, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTP, hcard⟩, hhit⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp, hhit p hp⟩, hcard⟩
    · rintro ⟨hT, hcard⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hT hp)).1, hcard⟩,
        fun p hp => (Finset.mem_filter.mp (hT hp)).2⟩
  unfold intersectionValue
  rw [Finset.sum_boole, hsets, Finset.card_powersetCard]

theorem coefficientPolynomial_eq_alternatingChoose (m : ℕ) (P : Finset ℕ)
    (hit : ℕ → Prop) :
    coefficientPolynomial m P hit = alternatingChoose m (hitSet P hit).card := by
  unfold coefficientPolynomial alternatingChoose
  apply Finset.sum_congr rfl
  intro r _
  rw [sum_intersectionValue_eq_choose]

theorem survives_eq_zero_count (P : Finset ℕ) (hit : ℕ → Prop) :
    survives P hit = (if (hitSet P hit).card = 0 then 1 else 0 : ℝ) := by
  classical
  unfold survives
  have heq : (∀ p ∈ P, ¬ hit p) ↔ (hitSet P hit).card = 0 := by
    rw [hitSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [heq]

theorem coefficientPolynomial_bounds (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) :
    coefficientPolynomial (2 * m + 1) P hit ≤ survives P hit ∧
      survives P hit ≤ coefficientPolynomial (2 * m) P hit := by
  rw [coefficientPolynomial_eq_alternatingChoose, coefficientPolynomial_eq_alternatingChoose,
    survives_eq_zero_count]
  exact alternatingChoose_bounds m _

theorem coefficientPolynomial_even_nonneg (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) :
    0 ≤ coefficientPolynomial (2 * m) P hit := by
  rw [coefficientPolynomial_eq_alternatingChoose]
  exact alternatingChoose_even_nonneg _ _

theorem coefficientPolynomial_gap (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) :
    coefficientPolynomial (2 * m) P hit - coefficientPolynomial (2 * m + 1) P hit =
      (((hitSet P hit).card).choose (2 * m + 1) : ℝ) := by
  rw [coefficientPolynomial_eq_alternatingChoose, coefficientPolynomial_eq_alternatingChoose]
  exact alternatingChoose_gap _ _

theorem coefficientPolynomial_eq_one_of_no_hits (m : ℕ) (P : Finset ℕ)
    (hit : ℕ → Prop) (h : ∀ p ∈ P, ¬ hit p) : coefficientPolynomial m P hit = 1 := by
  classical
  have hset : hitSet P hit = ∅ := Finset.filter_eq_empty_iff.mpr h
  rw [coefficientPolynomial_eq_alternatingChoose, hset, Finset.card_empty,
    alternatingChoose_zero]

noncomputable def blockUpper (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (hit : ℕ → Prop) : ℝ :=
  ∏ j ∈ B, coefficientPolynomial (2 * orders j) (blocks j) hit

noncomputable def blockCorrection (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (hit : ℕ → Prop) : ℝ :=
  ∑ j ∈ B,
    (coefficientPolynomial (2 * orders j) (blocks j) hit -
      coefficientPolynomial (2 * orders j + 1) (blocks j) hit) *
      ∏ i ∈ B.erase j, coefficientPolynomial (2 * orders i) (blocks i) hit

noncomputable def blockLower (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (hit : ℕ → Prop) : ℝ :=
  blockUpper B blocks orders hit - blockCorrection B blocks orders hit

theorem block_bounds (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (hit : ℕ → Prop) :
    blockLower B blocks orders hit ≤ survives (B.biUnion blocks) hit ∧
      survives (B.biUnion blocks) hit ≤ blockUpper B blocks orders hit := by
  classical
  have hUpperNonneg : 0 ≤ blockUpper B blocks orders hit :=
    Finset.prod_nonneg fun j _ => coefficientPolynomial_even_nonneg _ _ _
  have hEraseNonneg : ∀ j, 0 ≤ ∏ i ∈ B.erase j,
      coefficientPolynomial (2 * orders i) (blocks i) hit := by
    intro j
    exact Finset.prod_nonneg fun i _ => coefficientPolynomial_even_nonneg _ _ _
  have hCorrectionNonneg : ∀ j ∈ B, 0 ≤
      (coefficientPolynomial (2 * orders j) (blocks j) hit -
        coefficientPolynomial (2 * orders j + 1) (blocks j) hit) *
      ∏ i ∈ B.erase j, coefficientPolynomial (2 * orders i) (blocks i) hit := by
    intro j _
    rw [coefficientPolynomial_gap]
    exact mul_nonneg (Nat.cast_nonneg _) (hEraseNonneg j)
  by_cases hgood : ∀ j ∈ B, ∀ p ∈ blocks j, ¬ hit p
  · have hpoly : ∀ j ∈ B, ∀ m,
        coefficientPolynomial m (blocks j) hit = 1 := by
      intro j hj m
      exact coefficientPolynomial_eq_one_of_no_hits m (blocks j) hit (hgood j hj)
    have hupper : blockUpper B blocks orders hit = 1 := by
      unfold blockUpper
      apply Finset.prod_eq_one
      intro j hj
      exact hpoly j hj _
    have hcorr : blockCorrection B blocks orders hit = 0 := by
      unfold blockCorrection
      apply Finset.sum_eq_zero
      intro j hj
      rw [hpoly j hj _, hpoly j hj _, sub_self, zero_mul]
    have hsurv : survives (B.biUnion blocks) hit = 1 := by
      unfold survives
      apply if_pos
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact hgood j hj p hpj
    simp only [blockLower, hupper, hcorr, hsurv, sub_zero, le_refl, and_self]
  · have hbad : ∃ j ∈ B, ∃ p ∈ blocks j, hit p := by
      simpa only [not_forall, Classical.not_imp, not_not, exists_prop] using hgood
    obtain ⟨j, hj, p, hp, hhit⟩ := hbad
    have hsurvj : survives (blocks j) hit = 0 := by
      unfold survives
      exact if_neg (fun h => h p hp hhit)
    have hsurv : survives (B.biUnion blocks) hit = 0 := by
      unfold survives
      exact if_neg (fun h => h p (Finset.mem_biUnion.mpr ⟨j, hj, hp⟩) hhit)
    have hLj : coefficientPolynomial (2 * orders j + 1) (blocks j) hit ≤ 0 := by
      simpa only [hsurvj] using (coefficientPolynomial_bounds (orders j) (blocks j) hit).1
    have hProdLe : blockUpper B blocks orders hit ≤
        (coefficientPolynomial (2 * orders j) (blocks j) hit -
          coefficientPolynomial (2 * orders j + 1) (blocks j) hit) *
        ∏ i ∈ B.erase j, coefficientPolynomial (2 * orders i) (blocks i) hit := by
      unfold blockUpper
      rw [← Finset.mul_prod_erase B _ hj]
      exact mul_le_mul_of_nonneg_right (by linarith) (hEraseNonneg j)
    have hSumLe : blockUpper B blocks orders hit ≤ blockCorrection B blocks orders hit :=
      hProdLe.trans (Finset.single_le_sum hCorrectionNonneg hj)
    rw [hsurv]
    exact ⟨sub_nonpos.mpr hSumLe, hUpperNonneg⟩

theorem weighted_block_bounds {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (hit : ℕ → α → Prop) :
    (∑ x ∈ C, weight x * blockLower B blocks orders (fun p => hit p x)) ≤
        ∑ x ∈ C, weight x * survives (B.biUnion blocks) (fun p => hit p x) ∧
      (∑ x ∈ C, weight x * survives (B.biUnion blocks) (fun p => hit p x)) ≤
        ∑ x ∈ C, weight x * blockUpper B blocks orders (fun p => hit p x) := by
  constructor
  · apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (block_bounds B blocks orders (fun p => hit p x)).1 (hweight x hx)
  · apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (block_bounds B blocks orders (fun p => hit p x)).2 (hweight x hx)

theorem coefficient_divisor_support (P : Finset ℕ) {v m r : ℕ}
    (hv : 1 ≤ v) (hprime : ∀ p ∈ P, p.Prime) (hheight : ∀ p ∈ P, p ≤ v)
    (hr : r ≤ m) {T : Finset ℕ} (hT : T ∈ P.powersetCard r) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ v ^ m := by
  obtain ⟨hTP, hcard⟩ := Finset.mem_powersetCard.mp hT
  constructor
  · exact squarefree_primeSet_product T (fun p hp => hprime p (hTP hp))
  · calc
      (∏ p ∈ T, p) ≤ ∏ _p ∈ T, v := Finset.prod_le_prod' (fun p hp => hheight p (hTP hp))
      _ = v ^ r := by simp only [Finset.prod_const, hcard]
      _ ≤ v ^ m := Nat.pow_le_pow_right hv hr

noncomputable def intersectionMass {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (T : Finset ℕ) : ℝ :=
  ∑ x ∈ C, weight x * intersectionValue T (fun p => hit p x)

noncomputable def momentPolynomial (m : ℕ) (P : Finset ℕ) (M : Finset ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * ∑ T ∈ P.powersetCard r, M T

noncomputable def intersectionRemainder {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (X : ℝ) (g : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  intersectionMass C weight hit T - X * ∏ p ∈ T, g p

end BonferroniBlocks

namespace BonferroniDensity

open scoped BigOperators

noncomputable def elementarySum (P : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p

@[simp] theorem elementarySum_zero (P : Finset ℕ) (g : ℕ → ℝ) :
    elementarySum P g 0 = 1 := by simp [elementarySum]

theorem elementarySum_nonneg (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) : 0 ≤ elementarySum P g k := by
  apply Finset.sum_nonneg
  intro T hT
  exact Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hT).1 hp)

theorem elementarySum_insert (P : Finset ℕ) (g : ℕ → ℝ) {a : ℕ} (ha : a ∉ P) (k : ℕ) :
    elementarySum (insert a P) g (k + 1) =
      elementarySum P g (k + 1) + g a * elementarySum P g k := by
  classical
  have hdis : Disjoint (P.powersetCard (k + 1)) ((P.powersetCard k).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro T hT hTi
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hTi
    exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a U))
  have hinj : Set.InjOn (insert a) (P.powersetCard k : Set (Finset ℕ)) := by
    intro T hT U hU hEq
    have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
    have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
    have h := congrArg (fun S : Finset ℕ => S.erase a) hEq
    simpa only [Finset.erase_insert haT, Finset.erase_insert haU] using h
  unfold elementarySum
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdis, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  exact Finset.prod_insert (fun haT => ha ((Finset.mem_powersetCard.mp hT).1 haT))

theorem factorial_mul_elementarySum_le (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    (k.factorial : ℝ) * elementarySum P g k ≤ (∑ p ∈ P, g p) ^ k := by
  classical
  revert hg k
  induction P using Finset.induction_on with
  | empty =>
      intro _ k
      cases k with
      | zero => simp [elementarySum]
      | succ k =>
          have he : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          simp only [elementarySum, he, Finset.sum_empty, mul_zero, zero_pow (Nat.succ_ne_zero k), le_refl]
  | @insert a P ha ih =>
      intro hg k
      have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a P)
      have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
      have hsum : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hgP
      cases k with
      | zero => simp
      | succ k =>
          rw [elementarySum_insert P g ha, Finset.sum_insert ha]
          have hi0 := ih hgP k
          have hi1 := ih hgP (k + 1)
          calc
            (((k + 1).factorial : ℕ) : ℝ) *
                (elementarySum P g (k + 1) + g a * elementarySum P g k) =
                (((k + 1).factorial : ℕ) : ℝ) * elementarySum P g (k + 1) +
                  ((k + 1 : ℕ) : ℝ) * g a * ((k.factorial : ℝ) * elementarySum P g k) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
            _ ≤ (∑ p ∈ P, g p) ^ (k + 1) +
                ((k + 1 : ℕ) : ℝ) * g a * (∑ p ∈ P, g p) ^ k :=
              add_le_add hi1 (mul_le_mul_of_nonneg_left hi0 (by positivity))
            _ ≤ ((∑ p ∈ P, g p) + g a) ^ (k + 1) := by
              have h := pow_add_mul_le_add_pow hsum
                (show 0 ≤ 2 * (∑ p ∈ P, g p) + g a by positivity) (k + 1)
              simpa only [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using h
            _ = _ := by rw [add_comm]

theorem elementarySum_le_pow_div_factorial (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) {A : ℝ} (_hA : 0 ≤ A)
    (hsum : ∑ p ∈ P, g p ≤ A) (k : ℕ) :
    elementarySum P g k ≤ A ^ k / k.factorial := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
  calc
    elementarySum P g k * (k.factorial : ℝ) =
        (k.factorial : ℝ) * elementarySum P g k := mul_comm _ _
    _ ≤ (∑ p ∈ P, g p) ^ k := factorial_mul_elementarySum_le P g hg k
    _ ≤ A ^ k := pow_le_pow_left₀ (Finset.sum_nonneg hg) hsum k

theorem elementarySum_le_exponential (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) {A : ℝ} (hA : 0 ≤ A)
    (hsum : ∑ p ∈ P, g p ≤ A) (k : ℕ) :
    elementarySum P g k ≤ Real.exp (2 * A) / (2 : ℝ) ^ k := by
  calc
    elementarySum P g k ≤ A ^ k / k.factorial := elementarySum_le_pow_div_factorial P g hg hA hsum k
    _ = ((2 * A) ^ k / k.factorial) / (2 : ℝ) ^ k := by
      rw [mul_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.pow_div_factorial_le_exp (2 * A) (by positivity) k) (by positivity)

theorem exp_neg_three_mul_le_eulerProduct (P : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg2 : ∀ p ∈ P, g p ≤ 2 / 3)
    {A : ℝ} (hsum : ∑ p ∈ P, g p ≤ A) :
    Real.exp (-3 * A) ≤ ∏ p ∈ P, (1 - g p) := by
  have hpoint : ∀ p ∈ P, Real.exp (-3 * g p) ≤ 1 - g p := by
    intro p hp
    have h0 := hg0 p hp
    have h2 := hg2 p hp
    have hpos : 0 < 1 - g p := by linarith
    have hinv : (1 - g p)⁻¹ ≤ 1 + 3 * g p := by
      apply (inv_le_iff_one_le_mul₀ hpos).mpr
      nlinarith [mul_nonneg h0 (show 0 ≤ 2 - 3 * g p by linarith)]
    have hlog : -3 * g p ≤ Real.log (1 - g p) := by
      have h := Real.one_sub_inv_le_log_of_pos hpos
      linarith
    exact (Real.le_log_iff_exp_le hpos).mp hlog
  calc
    Real.exp (-3 * A) ≤ Real.exp (-3 * ∑ p ∈ P, g p) := Real.exp_le_exp.mpr (by linarith)
    _ = ∏ p ∈ P, Real.exp (-3 * g p) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hpoint

theorem relative_elementarySum_le_exponential (P : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg2 : ∀ p ∈ P, g p ≤ 2 / 3)
    {A : ℝ} (hA : 0 ≤ A) (hsum : ∑ p ∈ P, g p ≤ A) (k : ℕ) :
    elementarySum P g k / (∏ p ∈ P, (1 - g p)) ≤ Real.exp (5 * A) / (2 : ℝ) ^ k := by
  have hEuler := exp_neg_three_mul_le_eulerProduct P g hg0 hg2 hsum
  have hpos : 0 < ∏ p ∈ P, (1 - g p) := (Real.exp_pos _).trans_le hEuler
  have hexp : Real.exp (2 * A) / Real.exp (-3 * A) = Real.exp (5 * A) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    _ ≤ (Real.exp (2 * A) / (2 : ℝ) ^ k) / (∏ p ∈ P, (1 - g p)) :=
      div_le_div_of_nonneg_right (elementarySum_le_exponential P g hg0 hA hsum k) hpos.le
    _ ≤ (Real.exp (2 * A) / (2 : ℝ) ^ k) / Real.exp (-3 * A) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hEuler
    _ = (Real.exp (2 * A) / Real.exp (-3 * A)) / (2 : ℝ) ^ k := by ring
    _ = _ := by rw [hexp]

theorem prime_density_le_two_thirds (P : Finset ℕ) (g : ℕ → ℝ)
    (hprime : ∀ p ∈ P, p.Prime) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) : ∀ p ∈ P, g p ≤ 2 / 3 := by
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    have h := htwo hp
    linarith
  · have hp3 : 3 ≤ p := by have := (hprime p hp).two_le; omega
    apply (hdim p hp).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp3)

noncomputable def densityPolynomial (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * elementarySum P g r

@[simp] theorem densityPolynomial_zero (P : Finset ℕ) (g : ℕ → ℝ) :
    densityPolynomial 0 P g = 1 := by simp [densityPolynomial]

theorem densityPolynomial_succ (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    densityPolynomial (m + 1) P g = densityPolynomial m P g +
      (-1 : ℝ) ^ (m + 1) * elementarySum P g (m + 1) := by
  exact Finset.sum_range_succ _ _

theorem densityPolynomial_empty (m : ℕ) (g : ℕ → ℝ) :
    densityPolynomial m ∅ g = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [densityPolynomial_succ, ih]
      have he : (∅ : Finset ℕ).powersetCard (m + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp only [elementarySum, he, Finset.sum_empty, mul_zero, add_zero]

theorem densityPolynomial_insert (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ)
    {a : ℕ} (ha : a ∉ P) :
    densityPolynomial (m + 1) (insert a P) g =
      densityPolynomial (m + 1) P g - g a * densityPolynomial m P g := by
  induction m with
  | zero =>
      rw [densityPolynomial_succ, densityPolynomial_succ,
        elementarySum_insert P g ha]
      simp only [densityPolynomial_zero, elementarySum_zero, mul_one]
      ring
  | succ m ih =>
      rw [densityPolynomial_succ (m + 1) (insert a P), ih,
        elementarySum_insert P g ha (m + 1), densityPolynomial_succ (m + 1) P,
        densityPolynomial_succ m P, pow_succ (-1 : ℝ) (m + 1)]
      ring

theorem densityPolynomial_bounds (P : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1) (m : ℕ) :
    densityPolynomial (2 * m + 1) P g ≤ (∏ p ∈ P, (1 - g p)) ∧
      (∏ p ∈ P, (1 - g p)) ≤ densityPolynomial (2 * m) P g := by
  classical
  revert hg0 hg1 m
  induction P using Finset.induction_on with
  | empty => intro _ _ m; simp only [densityPolynomial_empty, Finset.prod_empty, le_refl, and_self]
  | @insert a P ha ih =>
      intro hg0 hg1 m
      have hga := hg0 a (Finset.mem_insert_self a P)
      have hgP0 : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg0 p (Finset.mem_insert_of_mem hp)
      have hgP1 : ∀ p ∈ P, g p ≤ 1 := fun p hp => hg1 p (Finset.mem_insert_of_mem hp)
      have hbase := ih hgP0 hgP1 m
      constructor
      · rw [densityPolynomial_insert (2 * m) P g ha, Finset.prod_insert ha]
        nlinarith [mul_nonneg hga (sub_nonneg.mpr hbase.2)]
      · cases m with
        | zero =>
            simp only [Nat.mul_zero, densityPolynomial_zero]
            apply Finset.prod_le_one
            · intro p hp
              exact sub_nonneg.mpr (hg1 p hp)
            · intro p hp
              linarith [hg0 p hp]
        | succ m =>
            have hlow := (ih hgP0 hgP1 m).1
            have hupp := (ih hgP0 hgP1 (m + 1)).2
            have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [hidx, densityPolynomial_insert (2 * m + 1) P g ha, Finset.prod_insert ha]
            rw [hidx] at hupp
            nlinarith [mul_nonneg hga (sub_nonneg.mpr hlow)]

theorem densityPolynomial_gap (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    densityPolynomial (2 * m) P g - densityPolynomial (2 * m + 1) P g =
      elementarySum P g (2 * m + 1) := by
  rw [densityPolynomial_succ]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  ring

theorem densityPolynomial_relative_error (P : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg2 : ∀ p ∈ P, g p ≤ 2 / 3)
    {A : ℝ} (hA : 0 ≤ A) (hsum : ∑ p ∈ P, g p ≤ A) (m : ℕ) :
    |densityPolynomial (2 * m) P g / (∏ p ∈ P, (1 - g p)) - 1| ≤
        Real.exp (5 * A) / (2 : ℝ) ^ (2 * m + 1) ∧
      |densityPolynomial (2 * m + 1) P g / (∏ p ∈ P, (1 - g p)) - 1| ≤
        Real.exp (5 * A) / (2 : ℝ) ^ (2 * m + 1) := by
  have hEuler := exp_neg_three_mul_le_eulerProduct P g hg0 hg2 hsum
  have hpos : 0 < ∏ p ∈ P, (1 - g p) := (Real.exp_pos _).trans_le hEuler
  have hb := densityPolynomial_bounds P g hg0 (fun p hp => by linarith [hg2 p hp]) m
  have hgap := densityPolynomial_gap m P g
  have htail := relative_elementarySum_le_exponential P g hg0 hg2 hA hsum (2 * m + 1)
  have hUP : 0 ≤ densityPolynomial (2 * m) P g / (∏ p ∈ P, (1 - g p)) - 1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hpos).mpr (by simpa using hb.2)
  have hLP : densityPolynomial (2 * m + 1) P g / (∏ p ∈ P, (1 - g p)) - 1 ≤ 0 := by
    apply sub_nonpos.mpr
    exact (div_le_iff₀ hpos).mpr (by simpa using hb.1)
  constructor
  · rw [abs_of_nonneg hUP]
    apply le_trans ?_ htail
    have hEq : densityPolynomial (2 * m) P g / (∏ p ∈ P, (1 - g p)) - 1 =
        (densityPolynomial (2 * m) P g - (∏ p ∈ P, (1 - g p))) /
          (∏ p ∈ P, (1 - g p)) := by
      field_simp
    rw [hEq]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)
  · rw [abs_of_nonpos hLP]
    apply le_trans ?_ htail
    have hEq : -(densityPolynomial (2 * m + 1) P g / (∏ p ∈ P, (1 - g p)) - 1) =
        ((∏ p ∈ P, (1 - g p)) - densityPolynomial (2 * m + 1) P g) /
          (∏ p ∈ P, (1 - g p)) := by
      field_simp
      ring
    rw [hEq]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)

theorem densityPolynomial_eq_momentPolynomial (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    densityPolynomial m P g = BonferroniBlocks.momentPolynomial m P (fun T => ∏ p ∈ T, g p) := rfl

end BonferroniDensity

namespace DisjointBlockExpansion

open scoped BigOperators

noncomputable def blockChoices (B : Finset ℕ) (blocks : ℕ → Finset ℕ) :
    Finset (∀ j ∈ B, Finset ℕ) := by
  classical
  exact B.pi fun j => (blocks j).powerset

@[simp] theorem mem_blockChoices {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {choice : ∀ j ∈ B, Finset ℕ} :
    choice ∈ blockChoices B blocks ↔ ∀ j (hj : j ∈ B), choice j hj ⊆ blocks j := by
  classical
  simp only [blockChoices, Finset.mem_pi, Finset.mem_powerset]

noncomputable def selectedUnion (B : Finset ℕ) (choice : ∀ j ∈ B, Finset ℕ) : Finset ℕ := by
  classical
  exact B.attach.biUnion fun j => choice j.1 j.2

theorem selectedUnion_subset {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {choice : ∀ j ∈ B, Finset ℕ} (hc : choice ∈ blockChoices B blocks) :
    selectedUnion B choice ⊆ B.biUnion blocks := by
  classical
  intro p hp
  obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨j.1, j.2, (mem_blockChoices.mp hc j.1 j.2) hpj⟩

theorem selectedUnion_inter_block {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    {choice : ∀ j ∈ B, Finset ℕ} (hc : choice ∈ blockChoices B blocks)
    (j : ℕ) (hj : j ∈ B) : selectedUnion B choice ∩ blocks j = choice j hj := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpu, hpj⟩ := Finset.mem_inter.mp hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hpu
    by_cases hij : i.1 = j
    · subst j
      exact hpi
    · exact False.elim ((Finset.disjoint_left.mp (hdis i.2 hj hij))
        ((mem_blockChoices.mp hc i.1 i.2) hpi) hpj)
  · intro hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨⟨j, hj⟩, Finset.mem_attach _ _, hp⟩, (mem_blockChoices.mp hc j hj) hp⟩

def intersectionChoices (B : Finset ℕ) (blocks : ℕ → Finset ℕ) (T : Finset ℕ) :
    ∀ j ∈ B, Finset ℕ := fun j _ => T ∩ blocks j

theorem intersectionChoices_mem (B : Finset ℕ) (blocks : ℕ → Finset ℕ) (T : Finset ℕ) :
    intersectionChoices B blocks T ∈ blockChoices B blocks := by
  apply mem_blockChoices.mpr
  intro j _
  exact Finset.inter_subset_right

theorem selectedUnion_intersectionChoices {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {T : Finset ℕ} (hT : T ⊆ B.biUnion blocks) :
    selectedUnion B (intersectionChoices B blocks T) = T := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_inter.mp hpj).1
  · intro hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hT hp)
    exact Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, Finset.mem_inter.mpr ⟨hp, hpj⟩⟩

theorem sum_subsets_product (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (F : ℕ → Finset ℕ → ℝ) :
    (∑ T ∈ (B.biUnion blocks).powerset, ∏ j ∈ B, F j (T ∩ blocks j)) =
      ∏ j ∈ B, ∑ T ∈ (blocks j).powerset, F j T := by
  classical
  symm
  rw [Finset.prod_sum]
  apply Finset.sum_bij (fun choice _ => selectedUnion B choice)
  · intro choice hc
    exact Finset.mem_powerset.mpr (selectedUnion_subset hc)
  · intro choice hc other ho heq
    funext j hj
    rw [← selectedUnion_inter_block hdis hc j hj, heq,
      selectedUnion_inter_block hdis ho j hj]
  · intro T hT
    exact ⟨intersectionChoices B blocks T, intersectionChoices_mem B blocks T,
      selectedUnion_intersectionChoices (Finset.mem_powerset.mp hT)⟩
  · intro choice hc
    conv_rhs => rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro j _
    rw [selectedUnion_inter_block hdis hc j.1 j.2]

def truncatedCoefficient (m : ℕ) (T : Finset ℕ) : ℝ :=
  if T.card ≤ m then (-1 : ℝ) ^ T.card else 0

def layerCoefficient (m : ℕ) (T : Finset ℕ) : ℝ :=
  if T.card = m then 1 else 0

theorem truncatedCoefficient_sum (m : ℕ) (P : Finset ℕ) (F : Finset ℕ → ℝ) :
    (∑ T ∈ P.powerset, truncatedCoefficient m T * F T) =
      BonferroniBlocks.momentPolynomial m P F := by
  classical
  let S := P.powerset.filter fun T => T.card ≤ m
  have hmap : ∀ T ∈ S, T.card ∈ Finset.range (m + 1) := by
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  calc
    _ = ∑ T ∈ S, (-1 : ℝ) ^ T.card * F T := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      unfold truncatedCoefficient
      split_ifs <;> simp
    _ = ∑ r ∈ Finset.range (m + 1), ∑ T ∈ S.filter (fun T => T.card = r),
        (-1 : ℝ) ^ T.card * F T :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := by
      unfold BonferroniBlocks.momentPolynomial
      apply Finset.sum_congr rfl
      intro r hr
      have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hsets : S.filter (fun T => T.card = r) = P.powersetCard r := by
        ext T
        simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hTP, _⟩, hcard⟩
          exact ⟨hTP, hcard⟩
        · rintro ⟨hTP, hcard⟩
          exact ⟨⟨hTP, by omega⟩, hcard⟩
      rw [hsets, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]

theorem truncatedCoefficient_evaluation (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) :
    (∑ T ∈ P.powerset, truncatedCoefficient m T * BonferroniBlocks.intersectionValue T hit) =
      BonferroniBlocks.coefficientPolynomial m P hit :=
  truncatedCoefficient_sum m P (fun T => BonferroniBlocks.intersectionValue T hit)

theorem layerCoefficient_evaluation (m : ℕ) (P : Finset ℕ) (hit : ℕ → Prop) :
    (∑ T ∈ P.powerset, layerCoefficient m T * BonferroniBlocks.intersectionValue T hit) =
      (((BonferroniBlocks.hitSet P hit).card).choose m : ℝ) := by
  classical
  calc
    _ = ∑ T ∈ P.powersetCard m, BonferroniBlocks.intersectionValue T hit := by
      rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      unfold layerCoefficient
      split_ifs <;> simp
    _ = _ := BonferroniBlocks.sum_intersectionValue_eq_choose P hit m

theorem intersectionValue_eq_product {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {T : Finset ℕ} (hT : T ⊆ B.biUnion blocks) (hit : ℕ → Prop) :
    BonferroniBlocks.intersectionValue T hit =
      ∏ j ∈ B, BonferroniBlocks.intersectionValue (T ∩ blocks j) hit := by
  classical
  by_cases hhit : ∀ p ∈ T, hit p
  · have hlocal : ∀ j ∈ B, BonferroniBlocks.intersectionValue (T ∩ blocks j) hit = 1 := by
      intro j _
      apply if_pos
      intro p hp
      exact hhit p (Finset.mem_inter.mp hp).1
    unfold BonferroniBlocks.intersectionValue
    rw [if_pos hhit]
    symm
    exact Finset.prod_eq_one hlocal
  · have hbad : ∃ p ∈ T, ¬ hit p := by
      simpa only [not_forall, Classical.not_imp, exists_prop] using hhit
    obtain ⟨p, hp, hnot⟩ := hbad
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hT hp)
    have hlocal : BonferroniBlocks.intersectionValue (T ∩ blocks j) hit = 0 :=
      if_neg (fun h => hnot (h p (Finset.mem_inter.mpr ⟨hp, hpj⟩)))
    rw [BonferroniBlocks.intersectionValue, if_neg hhit]
    symm
    exact Finset.prod_eq_zero hj hlocal

noncomputable def globalCoefficient (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (localCoeff : ℕ → Finset ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  ∏ j ∈ B, localCoeff j (T ∩ blocks j)

theorem globalCoefficient_evaluation (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (localCoeff : ℕ → Finset ℕ → ℝ) (hit : ℕ → Prop) :
    (∑ T ∈ (B.biUnion blocks).powerset,
      globalCoefficient B blocks localCoeff T * BonferroniBlocks.intersectionValue T hit) =
      ∏ j ∈ B, ∑ T ∈ (blocks j).powerset, localCoeff j T * BonferroniBlocks.intersectionValue T hit := by
  calc
    _ = ∑ T ∈ (B.biUnion blocks).powerset,
        ∏ j ∈ B, localCoeff j (T ∩ blocks j) * BonferroniBlocks.intersectionValue (T ∩ blocks j) hit := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [intersectionValue_eq_product (Finset.mem_powerset.mp hT), Finset.prod_mul_distrib]
      rfl
    _ = _ := sum_subsets_product B blocks hdis
      (fun j T => localCoeff j T * BonferroniBlocks.intersectionValue T hit)

noncomputable def upperCoefficient (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (T : Finset ℕ) : ℝ :=
  globalCoefficient B blocks (fun j => truncatedCoefficient (2 * orders j)) T

noncomputable def correctionCoefficient (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (j : ℕ) (T : Finset ℕ) : ℝ :=
  globalCoefficient B blocks
    (fun i => if i = j then layerCoefficient (2 * orders i + 1)
      else truncatedCoefficient (2 * orders i)) T

noncomputable def lowerCoefficient (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (T : Finset ℕ) : ℝ :=
  upperCoefficient B blocks orders T - ∑ j ∈ B, correctionCoefficient B blocks orders j T

theorem upperCoefficient_evaluation (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (hit : ℕ → Prop) :
    (∑ T ∈ (B.biUnion blocks).powerset,
      upperCoefficient B blocks orders T * BonferroniBlocks.intersectionValue T hit) =
      BonferroniBlocks.blockUpper B blocks orders hit := by
  unfold upperCoefficient
  rw [globalCoefficient_evaluation B blocks hdis]
  simp_rw [truncatedCoefficient_evaluation]
  rfl

theorem correctionCoefficient_evaluation (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (hit : ℕ → Prop) (j : ℕ) (hj : j ∈ B) :
    (∑ T ∈ (B.biUnion blocks).powerset,
      correctionCoefficient B blocks orders j T * BonferroniBlocks.intersectionValue T hit) =
      (BonferroniBlocks.coefficientPolynomial (2 * orders j) (blocks j) hit -
        BonferroniBlocks.coefficientPolynomial (2 * orders j + 1) (blocks j) hit) *
      ∏ i ∈ B.erase j, BonferroniBlocks.coefficientPolynomial (2 * orders i) (blocks i) hit := by
  classical
  unfold correctionCoefficient
  rw [globalCoefficient_evaluation B blocks hdis]
  rw [← Finset.mul_prod_erase B _ hj]
  simp only [ite_true]
  rw [layerCoefficient_evaluation, ← BonferroniBlocks.coefficientPolynomial_gap]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp only [if_neg hij]
  exact truncatedCoefficient_evaluation _ _ _

theorem lowerCoefficient_evaluation (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (hit : ℕ → Prop) :
    (∑ T ∈ (B.biUnion blocks).powerset,
      lowerCoefficient B blocks orders T * BonferroniBlocks.intersectionValue T hit) =
      BonferroniBlocks.blockLower B blocks orders hit := by
  unfold lowerCoefficient BonferroniBlocks.blockLower BonferroniBlocks.blockCorrection
  simp_rw [sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm,
    upperCoefficient_evaluation B blocks hdis]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [sub_mul] using correctionCoefficient_evaluation B blocks hdis orders hit j hj

@[simp] theorem truncatedCoefficient_ne_zero_iff (m : ℕ) (T : Finset ℕ) :
    truncatedCoefficient m T ≠ 0 ↔ T.card ≤ m := by
  unfold truncatedCoefficient
  split_ifs <;> simp_all

@[simp] theorem layerCoefficient_ne_zero_iff (m : ℕ) (T : Finset ℕ) :
    layerCoefficient m T ≠ 0 ↔ T.card = m := by
  unfold layerCoefficient
  split_ifs <;> simp_all

theorem truncatedCoefficient_abs_le (m : ℕ) (T : Finset ℕ) :
    |truncatedCoefficient m T| ≤ 1 := by
  unfold truncatedCoefficient
  split_ifs <;> simp

theorem layerCoefficient_abs_le (m : ℕ) (T : Finset ℕ) :
    |layerCoefficient m T| ≤ 1 := by
  unfold layerCoefficient
  split_ifs <;> simp

theorem globalCoefficient_abs_le (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (localCoeff : ℕ → Finset ℕ → ℝ) (T : Finset ℕ)
    (hlocal : ∀ j ∈ B, |localCoeff j (T ∩ blocks j)| ≤ 1) :
    |globalCoefficient B blocks localCoeff T| ≤ 1 := by
  unfold globalCoefficient
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) hlocal

theorem upperCoefficient_abs_le (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (T : Finset ℕ) : |upperCoefficient B blocks orders T| ≤ 1 :=
  globalCoefficient_abs_le B blocks _ T (fun _ _ => truncatedCoefficient_abs_le _ _)

theorem correctionCoefficient_abs_le (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (j : ℕ) (T : Finset ℕ) : |correctionCoefficient B blocks orders j T| ≤ 1 := by
  apply globalCoefficient_abs_le
  intro i _
  split_ifs
  · exact layerCoefficient_abs_le _ _
  · exact truncatedCoefficient_abs_le _ _

theorem correctionCoefficient_own_card {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {j : ℕ} {T : Finset ℕ} (hj : j ∈ B)
    (hc : correctionCoefficient B blocks orders j T ≠ 0) :
    (T ∩ blocks j).card = 2 * orders j + 1 := by
  have h := Finset.prod_ne_zero_iff.mp hc j hj
  simpa only [ite_true, layerCoefficient_ne_zero_iff] using h

theorem correctionCoefficient_other_card {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {i j : ℕ} {T : Finset ℕ} (hi : i ∈ B) (hij : i ≠ j)
    (hc : correctionCoefficient B blocks orders j T ≠ 0) :
    (T ∩ blocks i).card ≤ 2 * orders i := by
  have h := Finset.prod_ne_zero_iff.mp hc i hi
  simpa only [if_neg hij, truncatedCoefficient_ne_zero_iff] using h

theorem correctionCoefficient_disjoint {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {i j : ℕ} {T : Finset ℕ} (hi : i ∈ B) (_hj : j ∈ B) (hij : i ≠ j)
    (hiC : correctionCoefficient B blocks orders i T ≠ 0) :
    correctionCoefficient B blocks orders j T = 0 := by
  by_contra hjC
  have hown := correctionCoefficient_own_card hi hiC
  have hother := correctionCoefficient_other_card hi hij hjC
  omega

theorem upperCoefficient_zero_of_correction {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {j : ℕ} {T : Finset ℕ} (hj : j ∈ B)
    (hc : correctionCoefficient B blocks orders j T ≠ 0) : upperCoefficient B blocks orders T = 0 := by
  have hcard := correctionCoefficient_own_card hj hc
  apply Finset.prod_eq_zero hj
  change (if (T ∩ blocks j).card ≤ 2 * orders j then (-1 : ℝ) ^ (T ∩ blocks j).card else 0) = 0
  rw [if_neg (by omega)]

theorem lowerCoefficient_abs_le (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (orders : ℕ → ℕ) (T : Finset ℕ) : |lowerCoefficient B blocks orders T| ≤ 1 := by
  classical
  by_cases hactive : ∃ j ∈ B, correctionCoefficient B blocks orders j T ≠ 0
  · obtain ⟨j, hj, hjC⟩ := hactive
    have hsum : (∑ i ∈ B, correctionCoefficient B blocks orders i T) =
        correctionCoefficient B blocks orders j T := by
      apply Finset.sum_eq_single_of_mem j hj
      intro i hi hij
      exact correctionCoefficient_disjoint hj hi hij.symm hjC
    rw [lowerCoefficient, upperCoefficient_zero_of_correction hj hjC, hsum, zero_sub, abs_neg]
    exact correctionCoefficient_abs_le _ _ _ _ _
  · have hsum : (∑ j ∈ B, correctionCoefficient B blocks orders j T) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      by_contra hjC
      exact hactive ⟨j, hj, hjC⟩
    rw [lowerCoefficient, hsum, sub_zero]
    exact upperCoefficient_abs_le _ _ _ _

theorem prod_inter_blocks {M : Type*} [CommMonoid M] (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    {T : Finset ℕ} (hT : T ⊆ B.biUnion blocks) (g : ℕ → M) :
    (∏ p ∈ T, g p) = ∏ j ∈ B, ∏ p ∈ T ∩ blocks j, g p := by
  classical
  have hparts : (B : Set ℕ).PairwiseDisjoint (fun j => T ∩ blocks j) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hUnion : B.biUnion (fun j => T ∩ blocks j) = T := by
    rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hT]
  calc
    (∏ p ∈ T, g p) = ∏ p ∈ B.biUnion (fun j => T ∩ blocks j), g p := by rw [hUnion]
    _ = _ := Finset.prod_biUnion hparts

theorem globalCoefficient_density (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (localCoeff : ℕ → Finset ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ T ∈ (B.biUnion blocks).powerset, globalCoefficient B blocks localCoeff T * ∏ p ∈ T, g p) =
      ∏ j ∈ B, ∑ T ∈ (blocks j).powerset, localCoeff j T * ∏ p ∈ T, g p := by
  calc
    _ = ∑ T ∈ (B.biUnion blocks).powerset,
        ∏ j ∈ B, localCoeff j (T ∩ blocks j) * ∏ p ∈ T ∩ blocks j, g p := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [prod_inter_blocks B blocks hdis (Finset.mem_powerset.mp hT), Finset.prod_mul_distrib]
      rfl
    _ = _ := sum_subsets_product B blocks hdis (fun j T => localCoeff j T * ∏ p ∈ T, g p)

theorem upperCoefficient_density (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (g : ℕ → ℝ) :
    (∑ T ∈ (B.biUnion blocks).powerset, upperCoefficient B blocks orders T * ∏ p ∈ T, g p) =
      ∏ j ∈ B, BonferroniDensity.densityPolynomial (2 * orders j) (blocks j) g := by
  unfold upperCoefficient
  rw [globalCoefficient_density B blocks hdis]
  simp_rw [truncatedCoefficient_sum, ← BonferroniDensity.densityPolynomial_eq_momentPolynomial]

theorem weighted_coefficient_expansion {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (Q : Finset ℕ) (coeff : Finset ℕ → ℝ) :
    (∑ T ∈ Q.powerset, coeff T * BonferroniBlocks.intersectionMass C weight hit T) =
      ∑ x ∈ C, weight x * ∑ T ∈ Q.powerset, coeff T * BonferroniBlocks.intersectionValue T (fun p => hit p x) := by
  unfold BonferroniBlocks.intersectionMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro T _
  ring

theorem global_main_remainder {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (Q : Finset ℕ) (coeff : Finset ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) :
    (∑ T ∈ Q.powerset, coeff T * BonferroniBlocks.intersectionMass C weight hit T) =
      X * (∑ T ∈ Q.powerset, coeff T * ∏ p ∈ T, g p) +
        ∑ T ∈ Q.powerset, coeff T * BonferroniBlocks.intersectionRemainder C weight hit X g T := by
  unfold BonferroniBlocks.intersectionRemainder
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring

theorem supported_remainder_bound (Q : Finset ℕ) (coeff E : Finset ℕ → ℝ)
    (hc : ∀ T ∈ Q.powerset, |coeff T| ≤ 1) :
    |∑ T ∈ Q.powerset, coeff T * E T| ≤
      ∑ T ∈ Q.powerset.filter (fun T => coeff T ≠ 0), |E T| := by
  classical
  have hreindex : (∑ T ∈ Q.powerset, coeff T * E T) =
      ∑ T ∈ Q.powerset.filter (fun T => coeff T ≠ 0), coeff T * E T := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T hT hnot
    have hz : coeff T = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_filter.mpr ⟨hT, hnz⟩)
    rw [hz, zero_mul]
  rw [hreindex]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro T hT
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc T (Finset.mem_filter.mp hT).1) (abs_nonneg _)

theorem weighted_global_coefficient_bounds {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) :
    (∑ T ∈ (B.biUnion blocks).powerset,
      lowerCoefficient B blocks orders T * BonferroniBlocks.intersectionMass C weight hit T) ≤
      (∑ x ∈ C, weight x * BonferroniBlocks.survives (B.biUnion blocks) (fun p => hit p x)) ∧
    (∑ x ∈ C, weight x * BonferroniBlocks.survives (B.biUnion blocks) (fun p => hit p x)) ≤
      ∑ T ∈ (B.biUnion blocks).powerset,
        upperCoefficient B blocks orders T * BonferroniBlocks.intersectionMass C weight hit T := by
  rw [weighted_coefficient_expansion, weighted_coefficient_expansion]
  simp_rw [lowerCoefficient_evaluation B blocks hdis, upperCoefficient_evaluation B blocks hdis]
  exact BonferroniBlocks.weighted_block_bounds C weight hweight B blocks orders hit

theorem layerCoefficient_density (m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (∑ T ∈ P.powerset, layerCoefficient m T * ∏ p ∈ T, g p) =
      BonferroniDensity.elementarySum P g m := by
  classical
  unfold BonferroniDensity.elementarySum
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  unfold layerCoefficient
  split_ifs <;> simp

theorem correctionCoefficient_density (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (g : ℕ → ℝ) (j : ℕ) (hj : j ∈ B) :
    (∑ T ∈ (B.biUnion blocks).powerset, correctionCoefficient B blocks orders j T * ∏ p ∈ T, g p) =
      BonferroniDensity.elementarySum (blocks j) g (2 * orders j + 1) *
        ∏ i ∈ B.erase j, BonferroniDensity.densityPolynomial (2 * orders i) (blocks i) g := by
  classical
  unfold correctionCoefficient
  rw [globalCoefficient_density B blocks hdis, ← Finset.mul_prod_erase B _ hj]
  simp only [ite_true]
  rw [layerCoefficient_density]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp only [if_neg hij]
  rw [truncatedCoefficient_sum]
  rfl

theorem lowerCoefficient_density (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders : ℕ → ℕ) (g : ℕ → ℝ) :
    (∑ T ∈ (B.biUnion blocks).powerset, lowerCoefficient B blocks orders T * ∏ p ∈ T, g p) =
      (∏ j ∈ B, BonferroniDensity.densityPolynomial (2 * orders j) (blocks j) g) -
        ∑ j ∈ B, BonferroniDensity.elementarySum (blocks j) g (2 * orders j + 1) *
          ∏ i ∈ B.erase j, BonferroniDensity.densityPolynomial (2 * orders i) (blocks i) g := by
  unfold lowerCoefficient
  simp_rw [sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, upperCoefficient_density B blocks hdis]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact correctionCoefficient_density B blocks hdis orders g j hj

theorem upperCoefficient_card {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {T : Finset ℕ}
    (hc : upperCoefficient B blocks orders T ≠ 0) (j : ℕ) (hj : j ∈ B) :
    (T ∩ blocks j).card ≤ 2 * orders j := by
  exact (truncatedCoefficient_ne_zero_iff _ _).mp (Finset.prod_ne_zero_iff.mp hc j hj)

theorem lowerCoefficient_card {B : Finset ℕ} {blocks : ℕ → Finset ℕ}
    {orders : ℕ → ℕ} {T : Finset ℕ}
    (hc : lowerCoefficient B blocks orders T ≠ 0) (j : ℕ) (hj : j ∈ B) :
    (T ∩ blocks j).card ≤ 2 * orders j + 1 := by
  classical
  by_cases hu : upperCoefficient B blocks orders T = 0
  · have hex : ∃ i ∈ B, correctionCoefficient B blocks orders i T ≠ 0 := by
      by_contra hnone
      have hsum : (∑ i ∈ B, correctionCoefficient B blocks orders i T) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_contra hiC
        exact hnone ⟨i, hi, hiC⟩
      apply hc
      rw [lowerCoefficient, hu, hsum, sub_self]
    obtain ⟨i, hi, hiC⟩ := hex
    by_cases hji : j = i
    · subst j
      exact le_of_eq (correctionCoefficient_own_card hi hiC)
    · exact (correctionCoefficient_other_card hj hji hiC).trans (Nat.le_succ _)
  · exact (upperCoefficient_card hu j hj).trans (Nat.le_succ _)

theorem prime_product_support (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (budget height : ℕ → ℕ) (hheight : ∀ j ∈ B, 1 ≤ height j)
    (hprime : ∀ j ∈ B, ∀ p ∈ blocks j, p.Prime)
    (hsize : ∀ j ∈ B, ∀ p ∈ blocks j, p ≤ height j)
    {T : Finset ℕ} (hT : T ⊆ B.biUnion blocks)
    (hcard : ∀ j ∈ B, (T ∩ blocks j).card ≤ budget j) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ ∏ j ∈ B, height j ^ budget j := by
  constructor
  · apply squarefree_primeSet_product
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hT hp)
    exact hprime j hj p hpj
  · have hprod : (∏ p ∈ T, p) = ∏ j ∈ B, ∏ p ∈ T ∩ blocks j, p := by
      simpa only [id_eq] using prod_inter_blocks B blocks hdis hT id
    rw [hprod]
    apply Finset.prod_le_prod'
    intro j hj
    exact (BonferroniBlocks.coefficient_divisor_support (blocks j) (hheight j hj)
      (hprime j hj) (hsize j hj) (hcard j hj)
      (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)).2

theorem lowerCoefficient_prime_support (B : Finset ℕ) (blocks : ℕ → Finset ℕ)
    (hdis : (B : Set ℕ).Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (orders height : ℕ → ℕ) (hheight : ∀ j ∈ B, 1 ≤ height j)
    (hprime : ∀ j ∈ B, ∀ p ∈ blocks j, p.Prime)
    (hsize : ∀ j ∈ B, ∀ p ∈ blocks j, p ≤ height j)
    {T : Finset ℕ} (hT : T ⊆ B.biUnion blocks) (hc : lowerCoefficient B blocks orders T ≠ 0) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ ∏ j ∈ B, height j ^ (2 * orders j + 1) :=
  prime_product_support B blocks hdis (fun j => 2 * orders j + 1) height hheight hprime hsize hT
    (lowerCoefficient_card hc)

theorem prime_product_injective (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (Q.powerset : Set (Finset ℕ)) := by
  intro T hT U hU heq
  have hTprod : (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => hprime p (Finset.mem_powerset.mp hT hp))
  have hUprod : (∏ p ∈ U, p).primeFactors = U :=
    Nat.primeFactors_prod (fun p hp => hprime p (Finset.mem_powerset.mp hU hp))
  change (∏ p ∈ T, p) = (∏ p ∈ U, p) at heq
  rw [← hTprod, ← hUprod, heq]

end DisjointBlockExpansion

namespace PrimeDensityBlocks

open scoped BigOperators

def dyadicPrimes (n : ℕ) : Finset ℕ := (Finset.Ico n (2 * n)).filter Nat.Prime

@[simp] theorem mem_dyadicPrimes {n p : ℕ} :
    p ∈ dyadicPrimes n ↔ n ≤ p ∧ p < 2 * n ∧ p.Prime := by
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ico]
  tauto


theorem dyadicPrimes_card_le (n : ℕ) :
    ((dyadicPrimes n).card : ℝ) ≤ 1 + 255 * (1 + (n : ℝ) / Real.log n) := by
  by_cases hn : 2 ≤ n
  · have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hbound : ((dyadicPrimes n).card : ℝ) * Real.log (n : ℝ) ≤
        Chebyshev.theta (2 * (n : ℝ)) := by
      rw [← Nat.cast_two (R := ℝ), ← Nat.cast_mul, Chebyshev.theta_eq_sum_primesLE_log]
      calc
        _ = ∑ p ∈ dyadicPrimes n, Real.log (n : ℝ) := by simp
        _ ≤ ∑ p ∈ dyadicPrimes n, Real.log (p : ℝ) :=
          Finset.sum_le_sum fun p hp => Real.log_le_log (by positivity)
            (by exact_mod_cast (mem_dyadicPrimes.mp hp).1)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Nat.mem_primesLE.mpr ⟨(mem_dyadicPrimes.mp hp).2.1.le,
            (mem_dyadicPrimes.mp hp).2.2⟩)
          (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    have ht := Chebyshev.theta_le_log4_mul_x (x := 2 * (n : ℝ)) (by positivity)
    have hlog : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply le_of_mul_le_mul_right _ hl
    have hh := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2 * (n : ℝ) by positivity)
    rw [add_mul, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
    linarith
  · interval_cases n
    · norm_num [dyadicPrimes]
    · have h : dyadicPrimes 1 = ∅ := by decide
      norm_num [h]

theorem self_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega

theorem dyadic_density_sum_le (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℝ)
    (hg : ∀ p ∈ dyadicPrimes (2 ^ k), g p ≤ 2 / p) :
    (∑ p ∈ dyadicPrimes (2 ^ k), g p) ≤ 1532 / (k : ℝ) := by
  let n : ℕ := 2 ^ k
  have hnpos : (0 : ℝ) < n := by dsimp [n]; positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast self_le_two_pow k
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogeq : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hloglower : (k : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    rw [hlogeq]
    nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr hlog2)]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hsum : (∑ p ∈ dyadicPrimes n, g p) ≤ ((dyadicPrimes n).card : ℝ) * (2 / n) := by
    calc
      _ ≤ ∑ _p ∈ dyadicPrimes n, (2 / n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        apply (hg p hp).trans
        exact div_le_div_of_nonneg_left (by norm_num) hnpos
          (by exact_mod_cast (mem_dyadicPrimes.mp hp).1)
      _ = _ := by simp
  have hcount := dyadicPrimes_card_le n
  have hfirst : (512 : ℝ) / n ≤ 512 / (k : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hkpos hkn
  have hsecond : (510 : ℝ) / Real.log (n : ℝ) ≤ 1020 / (k : ℝ) := by
    apply (div_le_div_iff₀ hlogpos hkpos).mpr
    nlinarith
  calc
    (∑ p ∈ dyadicPrimes (2 ^ k), g p) ≤ ((dyadicPrimes n).card : ℝ) * (2 / n) := hsum
    _ ≤ (1 + 255 * (1 + (n : ℝ) / Real.log n)) * (2 / n) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (512 : ℝ) / n + 510 / Real.log (n : ℝ) := by field_simp; ring
    _ ≤ 512 / (k : ℝ) + 1020 / (k : ℝ) := add_le_add hfirst hsecond
    _ = _ := by ring

def geometricPrimes (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (2 ^ j)) (2 ^ (2 ^ (j + 1)))).filter Nat.Prime

@[simp] theorem mem_geometricPrimes {j p : ℕ} :
    p ∈ geometricPrimes j ↔ 2 ^ (2 ^ j) ≤ p ∧ p < 2 ^ (2 ^ (j + 1)) ∧ p.Prime := by
  simp only [geometricPrimes, Finset.mem_filter, Finset.mem_Ico]
  tauto

theorem dyadicPrimes_disjoint {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (dyadicPrimes (2 ^ k)) (dyadicPrimes (2 ^ l)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hk
  obtain ⟨hkp, hpk, _⟩ := mem_dyadicPrimes.mp hp
  obtain ⟨hlp, hpl, _⟩ := mem_dyadicPrimes.mp hk
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    rw [pow_succ, Nat.mul_comm] at hpow
    omega
  · have hpow : 2 ^ (l + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    rw [pow_succ, Nat.mul_comm] at hpow
    omega

theorem geometricPrimes_eq_dyadic_union (j : ℕ) :
    geometricPrimes j = (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).biUnion
      (fun k => dyadicPrimes (2 ^ k)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hlo, hhi, hprime⟩ := mem_geometricPrimes.mp hp
    let k := Nat.log 2 p
    have hklo : 2 ^ j ≤ k := Nat.le_log_of_pow_le (by norm_num) hlo
    have hkhi : k < 2 ^ (j + 1) := Nat.log_lt_of_lt_pow hprime.ne_zero hhi
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_Ico.mpr ⟨hklo, hkhi⟩, ?_⟩
    apply mem_dyadicPrimes.mpr
    refine ⟨Nat.pow_log_le_self 2 hprime.ne_zero, ?_, hprime⟩
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    simpa only [pow_succ, Nat.mul_comm] using h
  · intro hp
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hkp, hpk, hprime⟩ := mem_dyadicPrimes.mp hpk
    apply mem_geometricPrimes.mpr
    refine ⟨(Nat.pow_le_pow_right (by norm_num) hklo).trans hkp, ?_, hprime⟩
    have hpow : 2 ^ (k + 1) ≤ 2 ^ (2 ^ (j + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hkhi)
    rw [pow_succ, Nat.mul_comm] at hpow
    exact hpk.trans_le hpow

theorem geometric_reciprocal_sum_le (j : ℕ) :
    (∑ p ∈ geometricPrimes j, (2 : ℝ) / p) ≤ 1532 := by
  rw [geometricPrimes_eq_dyadic_union]
  rw [Finset.sum_biUnion (fun k _ l _ hkl => dyadicPrimes_disjoint hkl)]
  have hKpos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  calc
    _ ≤ ∑ k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1532 : ℝ) / (k : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := (Nat.one_le_pow _ _ (by norm_num)).trans (Finset.mem_Ico.mp hk).1
      exact dyadic_density_sum_le k hk1 (fun p => (2 : ℝ) / p) (fun _ _ => le_rfl)
    _ ≤ ∑ _k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1532 : ℝ) / (2 ^ j : ℕ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact div_le_div_of_nonneg_left (by norm_num) hKpos
        (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
    _ = 1532 := by
      have hcard : (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
        rw [Nat.card_Ico, pow_succ]
        omega
      simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp

theorem subset_geometric_density_sum_le (j : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ geometricPrimes j)
    (g : ℕ → ℝ) (hg : ∀ p ∈ Q, g p ≤ 2 / p) : (∑ p ∈ Q, g p) ≤ 1532 := by
  calc
    _ ≤ ∑ p ∈ Q, (2 : ℝ) / p := Finset.sum_le_sum hg
    _ ≤ ∑ p ∈ geometricPrimes j, (2 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
    _ ≤ _ := geometric_reciprocal_sum_le j

def lastBlock (V : ℕ) : ℕ := Nat.log 2 (Nat.log 2 V)

def blockIndices (V : ℕ) : Finset ℕ := Finset.range (lastBlock V + 1)

def primeBlock (P : Finset ℕ) (j : ℕ) : Finset ℕ := P ∩ geometricPrimes j

theorem geometricPrimes_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (geometricPrimes i) (geometricPrimes j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hil, hiu, _⟩ := mem_geometricPrimes.mp hp
  obtain ⟨hjl, hju, _⟩ := mem_geometricPrimes.mp hq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hexp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    have hpowers := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp
    omega
  · have hexp : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    have hpowers := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp
    omega

theorem primeBlock_pairwise (V : ℕ) (P : Finset ℕ) :
    (blockIndices V : Set ℕ).Pairwise fun i j => Disjoint (primeBlock P i) (primeBlock P j) := by
  intro i _ j _ hij
  exact (geometricPrimes_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right

theorem primeBlock_union (V : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hV : ∀ p ∈ P, p ≤ V) :
    (blockIndices V).biUnion (primeBlock P) = P := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_inter.mp hpj).1
  · intro hp
    have hpp := hprime p hp
    let k := Nat.log 2 p
    let j := Nat.log 2 k
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hpp.two_le)
    have hk0 : k ≠ 0 := by omega
    have hjlast : j ≤ lastBlock V := Nat.log_mono_right (Nat.log_mono_right (hV p hp))
    have hlo : 2 ^ (2 ^ j) ≤ p :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_log_le_self 2 hk0)).trans
        (Nat.pow_log_le_self 2 hpp.ne_zero)
    have hhi : p < 2 ^ (2 ^ (j + 1)) := by
      have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hpk : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      exact hpk.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hkj))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjlast),
      Finset.mem_inter.mpr ⟨hp, mem_geometricPrimes.mpr ⟨hlo, hhi, hpp⟩⟩⟩

theorem primeBlock_density_sum_le (P : Finset ℕ) (j : ℕ) (g : ℕ → ℝ)
    (hdim : ∀ p ∈ P, g p ≤ 2 / p) : (∑ p ∈ primeBlock P j, g p) ≤ 1532 :=
  subset_geometric_density_sum_le j _ Finset.inter_subset_right g
    (fun p hp => hdim p (Finset.mem_inter.mp hp).1)

def reverseOrder (m J j : ℕ) : ℕ := m + (J - j)

def supportCost (m J : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (J + 1), 2 ^ (j + 1) * (2 * reverseOrder m J j + 1)

theorem supportCost_succ (m J : ℕ) :
    supportCost m (J + 1) = supportCost (m + 1) J + 2 ^ (J + 2) * (2 * m + 1) := by
  unfold supportCost
  rw [Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range (J + 1), 2 ^ (j + 1) * (2 * reverseOrder m (J + 1) j + 1)) =
      ∑ j ∈ Finset.range (J + 1), 2 ^ (j + 1) * (2 * reverseOrder (m + 1) J j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have horder : reverseOrder m (J + 1) j = reverseOrder (m + 1) J j := by
      unfold reverseOrder
      omega
    rw [horder]
  rw [hsum]
  simp only [reverseOrder, Nat.sub_self, Nat.add_zero]

theorem supportCost_le (m J : ℕ) : supportCost m J ≤ (8 * m + 12) * 2 ^ J := by
  induction J generalizing m with
  | zero => simp [supportCost, reverseOrder]; omega
  | succ J ih =>
      rw [supportCost_succ]
      calc
        _ ≤ (8 * (m + 1) + 12) * 2 ^ J + 2 ^ (J + 2) * (2 * m + 1) :=
          Nat.add_le_add_right (ih (m + 1)) _
        _ = (8 * m + 12) * 2 ^ (J + 1) := by simp only [pow_add]; norm_num; ring

theorem supportCost_le_twelve (m J : ℕ) : supportCost m J ≤ 12 * (m + 1) * 2 ^ J := by
  apply (supportCost_le m J).trans
  exact Nat.mul_le_mul_right (2 ^ J) (by omega)

theorem lastBlock_lower_le (V : ℕ) (hV : 2 ≤ V) : 2 ^ (2 ^ lastBlock V) ≤ V := by
  have hlog1 : 1 ≤ Nat.log 2 V := Nat.le_log_of_pow_le (by norm_num) (by simpa using hV)
  have hlog0 : Nat.log 2 V ≠ 0 := by omega
  have hinner : 2 ^ lastBlock V ≤ Nat.log 2 V := Nat.pow_log_le_self 2 hlog0
  exact (Nat.pow_le_pow_right (by norm_num) hinner).trans (Nat.pow_log_le_self 2 (by omega))

theorem supportHeight_product_le (V m : ℕ) (hV : 2 ≤ V) :
    (∏ j ∈ blockIndices V, (2 ^ (2 ^ (j + 1))) ^ (2 * reverseOrder m (lastBlock V) j + 1)) ≤
      V ^ (12 * (m + 1)) := by
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  change 2 ^ supportCost m (lastBlock V) ≤ _
  calc
    _ ≤ 2 ^ (12 * (m + 1) * 2 ^ lastBlock V) :=
      Nat.pow_le_pow_right (by norm_num) (supportCost_le_twelve m (lastBlock V))
    _ = (2 ^ (2 ^ lastBlock V)) ^ (12 * (m + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (lastBlock_lower_le V hV) _

noncomputable def actualLowerCoefficient (V m : ℕ) (P : Finset ℕ) (T : Finset ℕ) : ℝ :=
  DisjointBlockExpansion.lowerCoefficient (blockIndices V) (primeBlock P)
    (reverseOrder m (lastBlock V)) T

theorem actualLowerCoefficient_support (V m : ℕ) (P : Finset ℕ) (hV : 2 ≤ V)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    {T : Finset ℕ} (hT : T ⊆ P) (hc : actualLowerCoefficient V m P T ≠ 0) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ V ^ (12 * (m + 1)) := by
  have hTu : T ⊆ (blockIndices V).biUnion (primeBlock P) := by
    simpa only [primeBlock_union V P hprime hsize] using hT
  have hbound := DisjointBlockExpansion.lowerCoefficient_prime_support (blockIndices V) (primeBlock P)
    (primeBlock_pairwise V P) (reverseOrder m (lastBlock V)) (fun j => 2 ^ (2 ^ (j + 1)))
    (fun j _ => Nat.one_le_pow _ _ (by norm_num))
    (fun j _ p hp => hprime p (Finset.mem_inter.mp hp).1)
    (fun j _ p hp => (mem_geometricPrimes.mp (Finset.mem_inter.mp hp).2).2.1.le) hTu hc
  exact ⟨hbound.1, hbound.2.trans (supportHeight_product_le V m hV)⟩

end PrimeDensityBlocks

namespace FundamentalBlockEstimate

open scoped BigOperators

theorem product_upper_estimate (B : Finset ℕ) (V U δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hUlo : ∀ j ∈ B, V j ≤ U j)
    (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j) :
    (∏ j ∈ B, V j) ≤ (∏ j ∈ B, U j) ∧
      (∏ j ∈ B, U j) ≤ (∏ j ∈ B, V j) * Real.exp (∑ j ∈ B, δ j) := by
  constructor
  · exact Finset.prod_le_prod (fun j hj => (hV j hj).le) hUlo
  · calc
      (∏ j ∈ B, U j) ≤ ∏ j ∈ B, V j * Real.exp (δ j) := by
        apply Finset.prod_le_prod
        · intro j hj
          exact (hV j hj).le.trans (hUlo j hj)
        · intro j hj
          apply (hUhi j hj).trans
          have h := Real.add_one_le_exp (δ j)
          simpa only [mul_comm, add_comm] using mul_le_mul_of_nonneg_left h (hV j hj).le
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]

theorem correction_upper_estimate (B : Finset ℕ) (V U G δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hδ : ∀ j ∈ B, 0 ≤ δ j)
    (hUlo : ∀ j ∈ B, V j ≤ U j) (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j)
    (hGhi : ∀ j ∈ B, G j ≤ δ j * V j) :
    (∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) ≤
      (∏ j ∈ B, V j) * (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := by
  classical
  have hVP : 0 < ∏ j ∈ B, V j := Finset.prod_pos hV
  calc
    _ ≤ ∑ j ∈ B, δ j * (∏ i ∈ B, V i) * Real.exp (∑ i ∈ B, δ i) := by
      apply Finset.sum_le_sum
      intro j hj
      have hEraseV : ∀ i ∈ B.erase j, 0 < V i := fun i hi => hV i (Finset.mem_of_mem_erase hi)
      have hEraseLo : ∀ i ∈ B.erase j, V i ≤ U i := fun i hi => hUlo i (Finset.mem_of_mem_erase hi)
      have hEraseHi : ∀ i ∈ B.erase j, U i ≤ (1 + δ i) * V i :=
        fun i hi => hUhi i (Finset.mem_of_mem_erase hi)
      have hEraseU := (product_upper_estimate (B.erase j) V U δ hEraseV hEraseLo hEraseHi).2
      have hEraseNonneg : 0 ≤ ∏ i ∈ B.erase j, U i :=
        Finset.prod_nonneg fun i hi => (hEraseV i hi).le.trans (hEraseLo i hi)
      have hS : (∑ i ∈ B.erase j, δ i) ≤ ∑ i ∈ B, δ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i hi _ => hδ i hi)
      calc
        G j * (∏ i ∈ B.erase j, U i) ≤
            (δ j * V j) * ((∏ i ∈ B.erase j, V i) * Real.exp (∑ i ∈ B.erase j, δ i)) :=
          mul_le_mul (hGhi j hj) hEraseU hEraseNonneg (mul_nonneg (hδ j hj) (hV j hj).le)
        _ = δ j * (∏ i ∈ B, V i) * Real.exp (∑ i ∈ B.erase j, δ i) := by
          rw [← Finset.mul_prod_erase B V hj]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS) (mul_nonneg (hδ j hj) hVP.le)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

theorem exp_sub_one_le_self_mul_exp (S : ℝ) : Real.exp S - 1 ≤ S * Real.exp S := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-S)) (Real.exp_pos S).le
  have hexp : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add]; simp
  rw [hexp] at h
  nlinarith

theorem global_relative_error (B : Finset ℕ) (V U G δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hδ : ∀ j ∈ B, 0 ≤ δ j)
    (hUlo : ∀ j ∈ B, V j ≤ U j) (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j)
    (hGlo : ∀ j ∈ B, 0 ≤ G j) (hGhi : ∀ j ∈ B, G j ≤ δ j * V j) :
    |(∏ j ∈ B, U j) / (∏ j ∈ B, V j) - 1| ≤
        (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) ∧
      |((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) /
          (∏ j ∈ B, V j) - 1| ≤
        (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := by
  have hVP : 0 < ∏ j ∈ B, V j := Finset.prod_pos hV
  have hS : 0 ≤ ∑ j ∈ B, δ j := Finset.sum_nonneg hδ
  have hE : 0 ≤ (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := mul_nonneg hS (Real.exp_pos _).le
  have hUpper := product_upper_estimate B V U δ hV hUlo hUhi
  have hCorr := correction_upper_estimate B V U G δ hV hδ hUlo hUhi hGhi
  have hCorr0 : 0 ≤ ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (hGlo j hj)
    apply Finset.prod_nonneg
    intro i hi
    exact (hV i (Finset.mem_of_mem_erase hi)).le.trans (hUlo i (Finset.mem_of_mem_erase hi))
  have hUpperQlo : 1 ≤ (∏ j ∈ B, U j) / (∏ j ∈ B, V j) :=
    (le_div_iff₀ hVP).mpr (by simpa using hUpper.1)
  have hUpperQhi : (∏ j ∈ B, U j) / (∏ j ∈ B, V j) ≤ Real.exp (∑ j ∈ B, δ j) :=
    (div_le_iff₀ hVP).mpr (by nlinarith [hUpper.2])
  have hExp := exp_sub_one_le_self_mul_exp (∑ j ∈ B, δ j)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    have hLowerQlo : 1 - (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) ≤
        ((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) / (∏ j ∈ B, V j) := by
      apply (le_div_iff₀ hVP).mpr
      nlinarith [hUpper.1]
    have hLowerQhi : ((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) /
        (∏ j ∈ B, V j) ≤ Real.exp (∑ j ∈ B, δ j) := by
      apply (div_le_iff₀ hVP).mpr
      nlinarith [hUpper.2]
    constructor <;> nlinarith

noncomputable def baseError (m : ℕ) : ℝ := Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)

theorem baseError_nonneg (m : ℕ) : 0 ≤ baseError m := by unfold baseError; positivity

theorem baseError_add (m t : ℕ) : baseError (m + t) = baseError m * (1 / 4 : ℝ) ^ t := by
  unfold baseError
  have hidx : 2 * (m + t) + 1 = (2 * m + 1) + 2 * t := by omega
  rw [hidx, pow_add, pow_mul, div_pow]
  norm_num
  field_simp

theorem sum_scheduled_error_le (m J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 2 * baseError m := by
  simp only [PrimeDensityBlocks.reverseOrder, baseError_add, ← Finset.mul_sum]
  rw [Finset.sum_flip]
  have hgeom : (∑ j ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ j) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      _ ≤ _ := sum_geometric_two_le _
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hgeom (baseError_nonneg m)

theorem six_baseError_le_exp (m : ℕ) (hm : 20000 ≤ m) :
    6 * baseError m ≤ Real.exp (-(m : ℝ) / 2) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hmR : (20000 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (2 : ℝ) ^ (2 * m + 1) = Real.exp (((2 * m + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsix : (6 : ℝ) ≤ Real.exp 5 := by
    have h := Real.add_one_le_exp 5
    norm_num at h
    exact h
  unfold baseError
  calc
    6 * (Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)) ≤
        Real.exp 5 * (Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)) :=
      mul_le_mul_of_nonneg_right hsix (by positivity)
    _ = Real.exp (5 + 5 * 1532 - ((2 * m + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [← mul_div_assoc, ← Real.exp_add, hpow, ← Real.exp_sub]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (2 * m + 1))
      push_cast at hmul ⊢
      nlinarith

theorem scheduled_global_error_le_exp (m J : ℕ) (hm : 20000 ≤ m) :
    (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) *
      Real.exp (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤
      Real.exp (-(m : ℝ) / 2) := by
  have hS := sum_scheduled_error_le m J
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j) :=
    Finset.sum_nonneg fun _ _ => baseError_nonneg _
  have hb := six_baseError_le_exp m hm
  have he1 : Real.exp (-(m : ℝ) / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hS1 : (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 1 := by
    nlinarith [baseError_nonneg m]
  have hexp : Real.exp (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 3 :=
    (Real.exp_le_exp.mpr hS1).trans Real.exp_one_lt_three.le
  calc
    _ ≤ (2 * baseError m) * 3 := mul_le_mul hS hexp (Real.exp_pos _).le (mul_nonneg (by norm_num) (baseError_nonneg m))
    _ = 6 * baseError m := by ring
    _ ≤ _ := hb

noncomputable def blockEuler (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ p ∈ PrimeDensityBlocks.primeBlock P j, (1 - g p)

noncomputable def blockUpperDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  BonferroniDensity.densityPolynomial (2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j)
    (PrimeDensityBlocks.primeBlock P j) g

noncomputable def blockOverflowDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  BonferroniDensity.elementarySum (PrimeDensityBlocks.primeBlock P j) g
    (2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j + 1)

theorem actual_local_density_inputs (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ)
    (hprime : ∀ p ∈ P, p.Prime) (hg0 : ∀ p ∈ P, 0 ≤ g p)
    (hdim : ∀ p ∈ P, g p ≤ 2 / p) (htwo : 2 ∈ P → g 2 ≤ 1 / 2) (j : ℕ) :
    0 < blockEuler P g j ∧
      blockEuler P g j ≤ blockUpperDensity V m P g j ∧
      blockUpperDensity V m P g j ≤
        (1 + baseError (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j)) * blockEuler P g j ∧
      0 ≤ blockOverflowDensity V m P g j ∧
      blockOverflowDensity V m P g j ≤
        baseError (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j) * blockEuler P g j := by
  let Q := PrimeDensityBlocks.primeBlock P j
  let t := PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j
  have hQ0 : ∀ p ∈ Q, 0 ≤ g p := fun p hp => hg0 p (Finset.mem_inter.mp hp).1
  have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
  have hQ2 : ∀ p ∈ Q, g p ≤ 2 / 3 := fun p hp => hcap p (Finset.mem_inter.mp hp).1
  have hsum : (∑ p ∈ Q, g p) ≤ 1532 := PrimeDensityBlocks.primeBlock_density_sum_le P j g hdim
  have heuler := BonferroniDensity.exp_neg_three_mul_le_eulerProduct Q g hQ0 hQ2 hsum
  have hpos : 0 < ∏ p ∈ Q, (1 - g p) := (Real.exp_pos _).trans_le heuler
  have hrel := BonferroniDensity.densityPolynomial_relative_error Q g hQ0 hQ2 (by norm_num) hsum t
  have hbound := BonferroniDensity.densityPolynomial_bounds Q g hQ0 (fun p hp => by linarith [hQ2 p hp]) t
  have htail := BonferroniDensity.relative_elementarySum_le_exponential Q g hQ0 hQ2 (by norm_num) hsum (2 * t + 1)
  refine ⟨hpos, hbound.2, ?_, BonferroniDensity.elementarySum_nonneg Q g hQ0 _, ?_⟩
  · change BonferroniDensity.densityPolynomial (2 * t) Q g ≤ (1 + baseError t) * (∏ p ∈ Q, (1 - g p))
    apply (div_le_iff₀ hpos).mp
    have h := (abs_le.mp hrel.1).2
    change BonferroniDensity.densityPolynomial (2 * t) Q g / (∏ p ∈ Q, (1 - g p)) - 1 ≤ baseError t at h
    linarith
  · exact (div_le_iff₀ hpos).mp htail

noncomputable def actualUpperDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ T ∈ P.powerset,
    DisjointBlockExpansion.upperCoefficient (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
      (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)) T * ∏ p ∈ T, g p

noncomputable def actualLowerDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ T ∈ P.powerset, PrimeDensityBlocks.actualLowerCoefficient V m P T * ∏ p ∈ T, g p

theorem actual_global_density_error (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ)
    (hm : 20000 ≤ m) (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |actualUpperDensity V m P g / (∏ p ∈ P, (1 - g p)) - 1| ≤ Real.exp (-(m : ℝ) / 2) ∧
      |actualLowerDensity V m P g / (∏ p ∈ P, (1 - g p)) - 1| ≤ Real.exp (-(m : ℝ) / 2) := by
  let B := PrimeDensityBlocks.blockIndices V
  let blocks := PrimeDensityBlocks.primeBlock P
  let orders := PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)
  have hdis := PrimeDensityBlocks.primeBlock_pairwise V P
  have hunion := PrimeDensityBlocks.primeBlock_union V P hprime hsize
  have hloc := actual_local_density_inputs V m P g hprime hg0 hdim htwo
  have hglob := global_relative_error B (blockEuler P g) (blockUpperDensity V m P g)
    (blockOverflowDensity V m P g) (fun j => baseError (orders j))
    (fun j _ => (hloc j).1) (fun j _ => baseError_nonneg _) (fun j _ => (hloc j).2.1)
    (fun j _ => (hloc j).2.2.1) (fun j _ => (hloc j).2.2.2.1) (fun j _ => (hloc j).2.2.2.2)
  have hError := scheduled_global_error_le_exp m (PrimeDensityBlocks.lastBlock V) hm
  have hEuler : (∏ j ∈ B, blockEuler P g j) = ∏ p ∈ P, (1 - g p) := by
    change (∏ j ∈ B, ∏ p ∈ blocks j, (1 - g p)) = _
    rw [← Finset.prod_biUnion hdis, hunion]
  have hUpper : actualUpperDensity V m P g = ∏ j ∈ B, blockUpperDensity V m P g j := by
    have h := DisjointBlockExpansion.upperCoefficient_density B blocks hdis orders g
    rw [hunion] at h
    exact h
  have hLower : actualLowerDensity V m P g =
      (∏ j ∈ B, blockUpperDensity V m P g j) -
        ∑ j ∈ B, blockOverflowDensity V m P g j * ∏ i ∈ B.erase j, blockUpperDensity V m P g i := by
    have h := DisjointBlockExpansion.lowerCoefficient_density B blocks hdis orders g
    rw [hunion] at h
    exact h
  rw [hUpper, hLower, ← hEuler]
  exact ⟨hglob.1.trans hError, hglob.2.trans hError⟩

noncomputable def actualUpperCoefficient (V m : ℕ) (P : Finset ℕ) (T : Finset ℕ) : ℝ :=
  DisjointBlockExpansion.upperCoefficient (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
    (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)) T

theorem actualUpperCoefficient_support (V m : ℕ) (P : Finset ℕ) (hV : 2 ≤ V)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    {T : Finset ℕ} (hT : T ⊆ P) (hc : actualUpperCoefficient V m P T ≠ 0) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ V ^ (12 * (m + 1)) := by
  have hTu : T ⊆ (PrimeDensityBlocks.blockIndices V).biUnion (PrimeDensityBlocks.primeBlock P) := by
    simpa only [PrimeDensityBlocks.primeBlock_union V P hprime hsize] using hT
  have hbound := DisjointBlockExpansion.prime_product_support (PrimeDensityBlocks.blockIndices V)
    (PrimeDensityBlocks.primeBlock P) (PrimeDensityBlocks.primeBlock_pairwise V P)
    (fun j => 2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j + 1)
    (fun j => 2 ^ (2 ^ (j + 1))) (fun j _ => Nat.one_le_pow _ _ (by norm_num))
    (fun j _ p hp => hprime p (Finset.mem_inter.mp hp).1)
    (fun j _ p hp => (PrimeDensityBlocks.mem_geometricPrimes.mp (Finset.mem_inter.mp hp).2).2.1.le)
    hTu (fun j hj => (DisjointBlockExpansion.upperCoefficient_card hc j hj).trans (Nat.le_succ _))
  exact ⟨hbound.1, hbound.2.trans (PrimeDensityBlocks.supportHeight_product_le V m hV)⟩

def levelSubsets (P : Finset ℕ) (L : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun T => (∏ p ∈ T, p) ≤ L

theorem coefficient_remainder_level_bound (P : Finset ℕ) (L : ℕ) (coeff E : Finset ℕ → ℝ)
    (hc : ∀ T ∈ P.powerset, |coeff T| ≤ 1)
    (hlevel : ∀ T ∈ P.powerset, coeff T ≠ 0 → (∏ p ∈ T, p) ≤ L) :
    |∑ T ∈ P.powerset, coeff T * E T| ≤ ∑ T ∈ levelSubsets P L, |E T| := by
  classical
  apply (DisjointBlockExpansion.supported_remainder_bound P coeff E hc).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨hTP, hnz⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTP, hlevel T hTP hnz⟩
  · intro T _ _
    exact abs_nonneg _

theorem additive_bounds_of_relative {D E ε : ℝ} (hE : 0 < E) (h : |D / E - 1| ≤ ε) :
    E - E * ε ≤ D ∧ D ≤ E + E * ε := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hDlo : (1 - ε) * E ≤ D := (le_div_iff₀ hE).mp (by linarith)
  have hDhi : D ≤ (1 + ε) * E := (div_le_iff₀ hE).mp (by linarith)
  constructor <;> nlinarith

theorem finite_fundamental_lemma {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (V m : ℕ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hV : 2 ≤ V) (hm : 20000 ≤ m) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-(m : ℝ) / 2) +
        ∑ T ∈ levelSubsets P (V ^ (12 * (m + 1))),
          |BonferroniBlocks.intersectionRemainder C weight hit X g T| := by
  let cU := actualUpperCoefficient V m P
  let cL := PrimeDensityBlocks.actualLowerCoefficient V m P
  let E := BonferroniBlocks.intersectionRemainder C weight hit X g
  have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
  have hEuler : 0 < ∏ p ∈ P, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [hcap p hp])
  have hDensity := actual_global_density_error V m P g hm hprime hsize hg0 hdim htwo
  have hUmain := additive_bounds_of_relative hEuler hDensity.1
  have hLmain := additive_bounds_of_relative hEuler hDensity.2
  have hRU := coefficient_remainder_level_bound P (V ^ (12 * (m + 1))) cU E
    (fun T _ => DisjointBlockExpansion.upperCoefficient_abs_le _ _ _ _)
    (fun T hT hnz => (actualUpperCoefficient_support V m P hV hprime hsize
      (Finset.mem_powerset.mp hT) hnz).2)
  have hRL := coefficient_remainder_level_bound P (V ^ (12 * (m + 1))) cL E
    (fun T _ => DisjointBlockExpansion.lowerCoefficient_abs_le _ _ _ _)
    (fun T hT hnz => (PrimeDensityBlocks.actualLowerCoefficient_support V m P hV hprime hsize
      (Finset.mem_powerset.mp hT) hnz).2)
  have hUdecomp := DisjointBlockExpansion.global_main_remainder C weight hit P cU X g
  have hLdecomp := DisjointBlockExpansion.global_main_remainder C weight hit P cL X g
  have hcounts := DisjointBlockExpansion.weighted_global_coefficient_bounds C weight hweight hit
    (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
    (PrimeDensityBlocks.primeBlock_pairwise V P)
    (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V))
  rw [PrimeDensityBlocks.primeBlock_union V P hprime hsize] at hcounts
  change (∑ T ∈ P.powerset, cL T * BonferroniBlocks.intersectionMass C weight hit T) ≤ _ ∧
    _ ≤ (∑ T ∈ P.powerset, cU T * BonferroniBlocks.intersectionMass C weight hit T) at hcounts
  rw [hUdecomp, hLdecomp] at hcounts
  change X * actualLowerDensity V m P g + (∑ T ∈ P.powerset, cL T * E T) ≤ _ ∧
    _ ≤ X * actualUpperDensity V m P g + (∑ T ∈ P.powerset, cU T * E T) at hcounts
  have hLo := mul_le_mul_of_nonneg_left hLmain.1 hX
  have hHi := mul_le_mul_of_nonneg_left hUmain.2 hX
  have hRLo := (abs_le.mp hRL).1
  have hRHi := (abs_le.mp hRU).2
  rw [abs_le]
  constructor <;> nlinarith


end FundamentalBlockEstimate

namespace ErdosInverseCRT
open scoped Classical

noncomputable def crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) : Finset (ZMod (∏ i,m i)) :=
  (Fintype.piFinset E).map (ZMod.prodEquivPi m hcop).symm.toEquiv.toEmbedding

theorem mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (r : ZMod (∏ i,m i)) :
    r ∈ crtResidues m hcop E ↔ ∀ i,(ZMod.prodEquivPi m hcop r) i ∈ E i := by
  constructor
  · intro hr
    obtain ⟨f,hf,hfr⟩ := Finset.mem_map.mp hr
    have he : ZMod.prodEquivPi m hcop r = f := by
      rw [← hfr]
      exact (ZMod.prodEquivPi m hcop).apply_symm_apply f
    rw [he]
    exact Fintype.mem_piFinset.mp hf
  · intro hr
    exact Finset.mem_map.mpr ⟨ZMod.prodEquivPi m hcop r,Fintype.mem_piFinset.mpr hr,
      (ZMod.prodEquivPi m hcop).symm_apply_apply r⟩

theorem crtResidues_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (E : ∀ i,Finset (ZMod (m i))) :
    (crtResidues m hcop E).card = ∏ i,(E i).card := by
  rw [crtResidues,Finset.card_map,Fintype.card_piFinset]

theorem intCast_mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (s : ℤ) :
    (s : ZMod (∏ i,m i)) ∈ crtResidues m hcop E ↔ ∀ i,(s : ZMod (m i)) ∈ E i := by
  rw [mem_crtResidues]
  have he (i : ι) : ZMod.prodEquivPi m hcop (s : ZMod (∏ j,m j)) i = (s : ZMod (m i)) := by
    rw [ZMod.prodEquivPi_apply]
    exact map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) s
  simp only [he]

end ErdosInverseCRT

namespace ErdosUnitLifts
open scoped Classical

noncomputable def crtNat {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) : Finset ℕ :=
  (ErdosInverseCRT.crtResidues m hcop E).image ZMod.val

theorem mem_crtNat {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) (hpos : 0 < ∏ i, m i) (k : ℕ) :
    k ∈ crtNat m hcop E ↔ k < ∏ i, m i ∧ ∀ i, (k : ZMod (m i)) ∈ E i := by
  let : NeZero (∏ i, m i) := ⟨hpos.ne'⟩
  constructor
  · intro hk
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    refine ⟨ZMod.val_lt r, ?_⟩
    have hh : (r.val : ZMod (∏ i, m i)) ∈ ErdosInverseCRT.crtResidues m hcop E := by
      simpa using hr
    have hx := ErdosInverseCRT.intCast_mem_crtResidues m hcop E (r.val : ℤ)
    simp only [Int.cast_natCast] at hx
    exact hx.mp hh
  · rintro ⟨hk,he⟩
    apply Finset.mem_image.mpr
    refine ⟨(k : ZMod (∏ i,m i)), ?_, ZMod.val_natCast_of_lt hk⟩
    have hx := ErdosInverseCRT.intCast_mem_crtResidues m hcop E (k : ℤ)
    simp only [Int.cast_natCast] at hx
    exact hx.mpr he

theorem crtNat_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) (hpos : 0 < ∏ i, m i) :
    (crtNat m hcop E).card = ∏ i, (E i).card := by
  let : NeZero (∏ i, m i) := ⟨hpos.ne'⟩
  rw [crtNat, Finset.card_image_of_injective _ (ZMod.val_injective _),
    ErdosInverseCRT.crtResidues_card]

end ErdosUnitLifts

open Finset Real Filter

private lemma prime_pos_prod (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    0 < ∏ p ∈ P, p := Finset.prod_pos fun p h => (hp p h).pos

private lemma prime_pairwise (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j : P => i.val.Coprime j.val) := by
  intro i j hij
  exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
    (fun h => hij (Subtype.ext h))

private lemma residue_interval_error (d : ℕ) [NeZero d] (r : ZMod d) (x M : ℝ)
    (hM : 0 ≤ M) :
    |(((Ico ⌈x⌉ ⌈x + M⌉).filter fun n : ℤ => (n : ZMod d) = r).card : ℝ) -
        M / (d : ℝ)| ≤ 1 := by
  let A := (x - (r.val : ℝ)) / d
  let B := (x + M - (r.val : ℝ)) / d
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdZ : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hAB : A ≤ B := div_le_div_of_nonneg_right (by linarith) hd.le
  let f : ℤ → ℤ := fun i => (r.val : ℤ) + (d : ℤ) * i
  have hinj : Function.Injective f := by
    intro i j h
    exact mul_left_cancel₀ hdZ.ne' (add_left_cancel h)
  have hrange (i : ℤ) : f i ∈ Ico ⌈x⌉ ⌈x+M⌉ ↔ i ∈ Ico ⌈A⌉ ⌈B⌉ := by
    simp only [mem_Ico, Int.ceil_le, Int.lt_ceil, f, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      A, B, div_le_iff₀ hd, lt_div_iff₀ hd]
    constructor <;> rintro ⟨hl, hh⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcast (i : ℤ) : (f i : ZMod d) = r := by
    simp [f]
  have himage : (Ico ⌈A⌉ ⌈B⌉).image f =
      (Ico ⌈x⌉ ⌈x + M⌉).filter fun n : ℤ => (n : ZMod d) = r := by
    ext n
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hrange i).mpr hi, hcast i⟩
    · rintro ⟨hn, hr⟩
      have hz : (r.val : ℤ) ≡ n [ZMOD (d : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
        simpa using hr.symm
      obtain ⟨i, hi⟩ := Int.modEq_iff_dvd.mp hz
      have he : f i = n := by dsimp [f]; linarith
      exact ⟨i, (hrange i).mp (he ▸ hn), he⟩
  rw [← himage, Finset.card_image_of_injective _ hinj]
  have hcard : (#(Ico ⌈A⌉ ⌈B⌉) : ℝ) = (⌈B⌉ : ℝ) - (⌈A⌉ : ℝ) := by
    exact_mod_cast Int.card_Ico_of_le _ _ (Int.ceil_mono hAB)
  have hBA : B - A = M / d := by dsimp [A,B]; rw [← sub_div]; ring_nf
  rw [hcard, ← hBA, abs_le]
  have hA1 := Int.le_ceil A
  have hA2 := Int.ceil_lt_add_one A
  have hB1 := Int.le_ceil B
  have hB2 := Int.ceil_lt_add_one B
  constructor <;> linarith

private lemma residue_set_interval_error (d : ℕ) [NeZero d] (E : Finset (ZMod d))
    (x M : ℝ) (hM : 0 ≤ M) :
    |(((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ => (n : ZMod d) ∈ E).card : ℝ) -
        M * (E.card : ℝ) / d| ≤ E.card := by
  let S := Ico ⌈x⌉ ⌈x+M⌉
  have hunion : S.filter (fun n : ℤ => (n : ZMod d) ∈ E) =
      E.biUnion (fun r => S.filter fun n : ℤ => (n : ZMod d) = r) := by
    ext n
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun h => ⟨_, h.2, h.1, rfl⟩, by rintro ⟨r, hr, hn, rfl⟩; exact ⟨hn,hr⟩⟩
  have hdis : (E : Set (ZMod d)).PairwiseDisjoint
      (fun r => S.filter fun n : ℤ => (n : ZMod d) = r) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun n ha hb =>
      hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  change |((S.filter _).card : ℝ) - _| ≤ _
  rw [hunion, card_biUnion hdis, Nat.cast_sum, show M * (E.card : ℝ) / d =
    ∑ _r ∈ E, M / (d : ℝ) by simp; ring, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ E, |((S.filter fun n : ℤ => (n : ZMod d) = r).card : ℝ) - M / (d : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ E, (1 : ℝ) := sum_le_sum fun r _ => residue_interval_error d r x M hM
    _ = _ := by simp

private lemma crt_int_interval (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (E : ∀ p : ℕ, Finset (ZMod p)) (x M : ℝ) (hM : 0 ≤ M) :
    |(((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ => ∀ p ∈ P, (n : ZMod p) ∈ E p).card : ℝ) -
      M * (∏ p ∈ P, ((E p).card : ℝ) / p)| ≤ (∏ p ∈ P, (E p).card : ℕ) := by
  let d := ∏ p : P, p.val
  have hd : d = ∏ p ∈ P, p := Finset.prod_coe_sort P id
  let : NeZero d := ⟨hd ▸ (prime_pos_prod P hp).ne'⟩
  let F : Finset (ZMod d) := ErdosInverseCRT.crtResidues (fun p : P => p.val)
    (prime_pairwise P hp) (fun p => E p.val)
  have hcard : F.card = ∏ p ∈ P, (E p).card := by
    rw [ErdosInverseCRT.crtResidues_card]
    exact Finset.prod_coe_sort P (fun p => (E p).card)
  have hmem (n : ℤ) : (n : ZMod d) ∈ F ↔ ∀ p ∈ P, (n : ZMod p) ∈ E p := by
    rw [ErdosInverseCRT.intCast_mem_crtResidues]
    exact ⟨fun h p hp => h ⟨p,hp⟩, fun h p => h p.val p.property⟩
  have he := residue_set_interval_error d F x M hM
  simp_rw [hmem] at he
  rw [hcard, hd, Nat.cast_prod, Nat.cast_prod, mul_div_assoc, ← Finset.prod_div_distrib] at he
  exact_mod_cast he

private lemma crt_nat_range (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (E : ∀ p : ℕ, Finset (ZMod p)) :
    ((range (∏ p ∈ P,p)).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∈ E p)).card =
      ∏ p ∈ P, (E p).card := by
  let d := ∏ p : P, p.val
  have hd : d = ∏ p ∈ P, p := Finset.prod_coe_sort P id
  have hdpos : 0 < d := hd ▸ prime_pos_prod P hp
  let F := ErdosUnitLifts.crtNat (fun p : P => p.val) (prime_pairwise P hp)
    (fun p => E p.val)
  have hEq : (range (∏ p ∈ P,p)).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∈ E p) = F := by
    ext n
    rw [ErdosUnitLifts.mem_crtNat _ _ _ hdpos, mem_filter, mem_range]
    change (_ < _ ∧ _) ↔ n < d ∧ _
    rw [hd]
    exact and_congr_right fun _ => ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p,hp⟩⟩
  rw [hEq, ErdosUnitLifts.crtNat_card _ _ _ hdpos]
  exact Finset.prod_coe_sort P (fun p => (E p).card)

private lemma toeuler (H : ℕ) :
    (H.totient : ℝ) = H * ∏ p ∈ H.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors H)
  push_cast at h
  exact h

private lemma coprime_iff_residues (H : ℕ) (hH : H ≠ 0) (n : ℤ) :
    n.natAbs.Coprime H ↔ ∀ p ∈ H.primeFactors, (n : ZMod p) ≠ 0 := by
  constructor
  · intro hn p hp hzero
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hn.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp this) (Nat.dvd_of_mem_primeFactors hp))
  · intro hn
    apply Nat.coprime_of_dvd
    intro p hp hpn hpH
    exact hn p (Nat.mem_primeFactors.mpr ⟨hp,hpH,hH⟩)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hpn))

private lemma euler_expansion (S : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ S, (1 - f p)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  have h : ∏ p ∈ S, (1 - f p) = ∏ p ∈ S, (-f p + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h, Finset.prod_add]
  exact Finset.sum_congr rfl fun T _ => by rw [Finset.prod_const_one, mul_one, Finset.prod_neg]


private lemma ind (P : Prop) [Decidable P] (b : Prop) [Decidable b] :
    (if P ∧ b then (1 : ℝ) else 0) = (if P then 1 else 0) * (if b then 1 else 0) := by
  by_cases P <;> by_cases b <;> simp [*]

/-- Inclusion-exclusion over the prime factors of the coprimality modulus. -/
private lemma coprime_interval_error (H : ℕ) (hH : H ≠ 0) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) (hdis : Disjoint T H.primeFactors)
    (E : ∀ p : ℕ, Finset (ZMod p)) (x M : ℝ) (hM : 0 ≤ M) :
    |(((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ T, (n : ZMod p) ∈ E p).card : ℝ) -
        (M * ((H.totient : ℝ) / H)) * (∏ p ∈ T, ((E p).card : ℝ) / p)| ≤
      (2 : ℝ) ^ H.primeFactors.card * ∏ p ∈ T, ((E p).card : ℝ) := by
  let S := H.primeFactors
  let I := Ico ⌈x⌉ ⌈x+M⌉
  let F : ∀ p : ℕ, Finset (ZMod p) := fun p => if p ∈ T then E p else {0}
  let K (A : Finset ℕ) := (I.filter fun n : ℤ => ∀ p ∈ T ∪ A, (n : ZMod p) ∈ F p).card
  have hdisA (A : Finset ℕ) (hA : A ∈ S.powerset) :
      Disjoint T A := hdis.mono_right (mem_powerset.mp hA)
  have hcA (A : Finset ℕ) (hA : A ∈ S.powerset) (n : ℤ) :
      (∀ p ∈ T ∪ A, (n : ZMod p) ∈ F p) ↔
      (∀ p ∈ T, (n : ZMod p) ∈ E p) ∧ (∀ p ∈ A, (n : ZMod p) = 0) := by
    have hnt p (hp : p ∈ A) : p ∉ T := fun ht => disjoint_left.mp (hdisA A hA) ht hp
    constructor
    · intro h
      exact ⟨fun p hp => by simpa [F, hp] using h p (mem_union_left _ hp),
        fun p hp => by simpa [F, hnt p hp] using h p (mem_union_right _ hp)⟩
    · rintro ⟨h1,h2⟩ p hp
      rcases mem_union.mp hp with hp | hp
      · simpa [F, hp] using h1 p hp
      · simpa [F, hnt p hp] using h2 p hp
  have hEuler : (H.totient : ℝ) / H = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [toeuler, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hH)]
  have he (A : Finset ℕ) (hA : A ∈ S.powerset) :
      |(K A : ℝ) - M * (∏ p ∈ T, ((E p).card : ℝ) / p) * ∏ p ∈ A, (p : ℝ)⁻¹| ≤
        ∏ p ∈ T, ((E p).card : ℝ) := by
    have he := crt_int_interval (T ∪ A) (fun p hp' => (mem_union.mp hp').elim (hp p)
      (fun hh => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hh))) F x M hM
    push_cast at he
    rw [prod_union (hdisA A hA), prod_union (hdisA A hA)] at he
    have h1 : (∏ p ∈ T, ((F p).card : ℝ) / p) = ∏ p ∈ T, ((E p).card : ℝ) / p :=
      prod_congr rfl fun p hp => by simp [F, hp]
    have h2 : (∏ p ∈ T, ((F p).card : ℝ)) = ∏ p ∈ T, ((E p).card : ℝ) :=
      prod_congr rfl fun p hp => by simp [F, hp]
    have h3 : (∏ p ∈ A, ((F p).card : ℝ) / p) = ∏ p ∈ A, (p : ℝ)⁻¹ :=
      prod_congr rfl fun p hp => by
        have hnt : p ∉ T := fun ht => disjoint_left.mp (hdisA A hA) ht hp
        simp [F, hnt, one_div]
    have h4 : (∏ p ∈ A, ((F p).card : ℝ)) = 1 :=
      prod_eq_one fun p hp => by
        have hnt : p ∉ T := fun ht => disjoint_left.mp (hdisA A hA) ht hp
        simp [F, hnt]
    rw [h1,h2,h3,h4,mul_one,← mul_assoc] at he
    exact he
  have hs : (((I.filter fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ T, (n : ZMod p) ∈ E p).card : ℝ)) =
        ∑ A ∈ S.powerset, (-1 : ℝ)^A.card * (K A : ℝ) := by
    simp only [K, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_sum, sum_comm (s := S.powerset)]
    apply sum_congr rfl
    intro n _
    rw [ind]
    have hInd : (if n.natAbs.Coprime H then (1 : ℝ) else 0) =
        ∏ p ∈ S, if (n : ZMod p) ≠ 0 then (1 : ℝ) else 0 := by
      by_cases h : n.natAbs.Coprime H
      · rw [if_pos h]
        symm
        exact prod_eq_one fun p hp => if_pos ((coprime_iff_residues H hH n).mp h p hp)
      · rw [if_neg h]
        have hn : ¬ ∀ p ∈ S, (n : ZMod p) ≠ 0 :=
          fun h' => h ((coprime_iff_residues H hH n).mpr h')
        push Not at hn
        obtain ⟨p,hp,hz⟩ := hn
        symm
        exact prod_eq_zero hp (if_neg (not_not_intro hz))
    rw [hInd]
    let f : ℕ → ℝ := fun p => if (n : ZMod p) = 0 then 1 else 0
    have hf p : (if (n : ZMod p) ≠ 0 then (1 : ℝ) else 0) = 1 - f p := by
      by_cases h : (n : ZMod p) = 0 <;> simp [f,h]
    have hprod : (∏ p ∈ S, if (n : ZMod p) ≠ 0 then (1 : ℝ) else 0) =
        ∑ A ∈ S.powerset, (-1 : ℝ)^A.card * ∏ p ∈ A, f p := by
      rw [← euler_expansion]
      exact prod_congr rfl fun p _ => hf p
    rw [hprod, sum_mul]
    apply sum_congr rfl
    intro A hA
    have hval : (∏ p ∈ A, f p) = (if ∀ p ∈ A, (n : ZMod p) = 0 then (1 : ℝ) else 0) := by
      split_ifs with h
      · exact prod_eq_one fun p hp => if_pos (h p hp)
      · push Not at h
        obtain ⟨p,hp,hz⟩ := h
        exact prod_eq_zero hp (if_neg hz)
    rw [hval]
    simp only [hcA A hA n, ind]
    ring
  change |((I.filter _).card : ℝ) - _| ≤ _
  rw [hs, hEuler, euler_expansion]
  have hm :
      M * (∑ A ∈ S.powerset, (-1 : ℝ)^A.card * ∏ p ∈ A, (p : ℝ)⁻¹) *
        (∏ p ∈ T, ((E p).card : ℝ) / p) =
      ∑ A ∈ S.powerset, (-1 : ℝ)^A.card *
        (M * (∏ p ∈ T, ((E p).card : ℝ) / p) * ∏ p ∈ A, (p : ℝ)⁻¹) := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun A _ => by ring
  rw [hm, ← sum_sub_distrib]
  calc
    _ ≤ ∑ A ∈ S.powerset, |(-1 : ℝ)^A.card * (K A : ℝ) -
        (-1 : ℝ)^A.card * (M * (∏ p ∈ T, ((E p).card : ℝ) / p) * ∏ p ∈ A, (p : ℝ)⁻¹)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ S.powerset, ∏ p ∈ T, ((E p).card : ℝ) := by
      apply sum_le_sum
      intro A hA
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact he A hA
    _ = _ := by simp [S]


private lemma omega_totient_bound (H : ℕ) (hH : 0 < H) :
    (2 : ℝ)^H.primeFactors.card ≤
      (4 : ℝ)^16 * Real.sqrt H * ((H.totient : ℝ) / H) := by
  let S := H.primeFactors
  let L := S.filter (· < 16)
  have hL : L.card ≤ 16 := by
    simpa using card_le_card (show L ⊆ range 16 from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hS (p : ℕ) (hp : p ∈ S) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hroot (p : ℕ) (hp : p ∈ S) :
      2 ≤ (if p < 16 then 4 else 1) * Real.sqrt p * (1 - (p : ℝ)⁻¹) := by
    have hp2 := hS p hp
    have hl : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
      linarith
    have hs := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p by linarith)
    rw [Real.sqrt_one] at hs
    split_ifs with h
    · calc
        (2 : ℝ) = 4 * 1 * (1 / 2) := by norm_num
        _ ≤ _ := by gcongr
    · have hp' : (16 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h
      have hs' := Real.sqrt_le_sqrt hp'
      rw [show Real.sqrt 16 = 4 by norm_num] at hs'
      calc
        (2 : ℝ) = 1 * 4 * (1 / 2) := by norm_num
        _ ≤ _ := by gcongr
  have heul : (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) = (H.totient : ℝ) / H := by
    rw [toeuler, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hH.ne')]
  have hprod : (∏ p ∈ S, Real.sqrt (p : ℝ)) ≤ Real.sqrt H := by
    rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd hH (Nat.prod_primeFactors_dvd H))
  calc
    _ = ∏ _p ∈ S, (2 : ℝ) := by simp [S]
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) hroot
    _ = (4 : ℝ)^L.card * (∏ p ∈ S, Real.sqrt (p : ℝ)) * ((H.totient : ℝ) / H) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, heul, ← Finset.prod_filter, prod_const]
    _ ≤ _ := by gcongr; norm_num


private lemma level_card (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ) :
    (FundamentalBlockEstimate.levelSubsets P D).card ≤ D + 1 := by
  let L := FundamentalBlockEstimate.levelSubsets P D
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  have hf : Set.InjOn f (↑L : Set (Finset ℕ)) := by
    apply (DisjointBlockExpansion.prime_product_injective P hp).mono
    exact fun _ h => (mem_filter.mp h).1
  have hs : L.image f ⊆ range (D + 1) := by
    intro k hk
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2)
  calc
    L.card = (L.image f).card := (card_image_of_injOn hf).symm
    _ ≤ _ := by simpa using card_le_card hs

set_option maxHeartbeats 1500000 in
private lemma m_sieve (H : ℕ) (hH : 0 < H) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hdis : Disjoint P H.primeFactors)
    (V m : ℕ) (hV : 2 ≤ V) (hm : 20000 ≤ m) (hsize : ∀ p ∈ P, p ≤ V)
    (E : ∀ p : ℕ, Finset (ZMod p)) (hE : ∀ p ∈ P, (E p).card ≤ 2)
    (hE2 : 2 ∈ P → (E 2).card ≤ 1) (x M : ℝ) (hHM : (H : ℝ) ≤ M) :
    let D := V ^ (12 * (m + 1))
    let X := M * ((H.totient : ℝ) / H)
    let W := ∏ p ∈ P, (1 - (E p).card / (p : ℝ))
    |(((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ P, (n : ZMod p) ∉ E p).card : ℝ) / X - W| ≤
      W * Real.exp (-(m : ℝ) / 2) + (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M := by
  dsimp only
  let D := V ^ (12 * (m + 1))
  let X := M * ((H.totient : ℝ) / H)
  let W := ∏ p ∈ P, (1 - (E p).card / (p : ℝ))
  have hM : 0 < M := (Nat.cast_pos.mpr hH).trans_le hHM
  have hden : 0 < (H.totient : ℝ) / H :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hH)) (Nat.cast_pos.mpr hH)
  have hX : 0 < X := mul_pos hM hden
  let C := (Ico ⌈x⌉ ⌈x+M⌉).filter (fun n : ℤ => n.natAbs.Coprime H)
  let hit (p : ℕ) (n : ℤ) := (n : ZMod p) ∈ E p
  let g (p : ℕ) : ℝ := ((E p).card : ℝ) / p
  have hs := FundamentalBlockEstimate.finite_fundamental_lemma C (fun _ => 1)
    (fun _ _ => zero_le_one) hit V m P X g hV hm hX.le hp hsize
    (fun p _ => by dsimp [g]; positivity)
    (fun p h => div_le_div_of_nonneg_right (by exact_mod_cast hE p h) (Nat.cast_nonneg _))
    (fun h => by dsimp [g]; exact div_le_div_of_nonneg_right (by exact_mod_cast hE2 h) (by norm_num))
  have hC : (∑ n ∈ C, (1 : ℝ) * BonferroniBlocks.survives P (fun p => hit p n)) =
      (((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ P, (n : ZMod p) ∉ E p).card : ℝ) := by
    rw [← filter_filter, card_filter, Nat.cast_sum]
    simp only [BonferroniBlocks.survives, hit, C, one_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_congr rfl fun n _ => by split_ifs <;> rfl
  rw [hC] at hs
  have hrem (T : Finset ℕ) (hT : T ∈ FundamentalBlockEstimate.levelSubsets P D) :
      |BonferroniBlocks.intersectionRemainder C (fun _ => 1) hit X g T| ≤
      (4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) * D := by
    have hTP : T ⊆ P := mem_powerset.mp (mem_filter.mp hT).1
    have hTD : (∏ p ∈ T, p) ≤ D := (mem_filter.mp hT).2
    have he := coprime_interval_error H hH.ne' T (fun p h => hp p (hTP h))
      (hdis.mono_left hTP) E x M hM.le
    have heq : BonferroniBlocks.intersectionMass C (fun _ => 1) hit T =
        (((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ =>
          n.natAbs.Coprime H ∧ ∀ p ∈ T, (n : ZMod p) ∈ E p).card : ℝ) := by
      rw [← filter_filter, card_filter, Nat.cast_sum]
      simp only [BonferroniBlocks.intersectionMass, BonferroniBlocks.intersectionValue,
        one_mul, hit, C, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_congr rfl fun n _ => by split_ifs <;> rfl
    rw [BonferroniBlocks.intersectionRemainder, heq]
    refine he.trans ?_
    have hprod : (∏ p ∈ T, ((E p).card : ℝ)) ≤ D := by
      rw [← Nat.cast_prod]
      have hcard (p : ℕ) (hpT : p ∈ T) : (E p).card ≤ p := by
        let : NeZero p := ⟨(hp p (hTP hpT)).ne_zero⟩
        simpa only [ZMod.card] using (Finset.card_le_univ (E p))
      exact_mod_cast (Finset.prod_le_prod' hcard).trans hTD
    have hω := omega_totient_bound H hH
    have hsq := Real.sqrt_le_sqrt hHM
    calc
      _ ≤ ((4 : ℝ)^16 * Real.sqrt H * ((H.totient : ℝ) / H)) * D :=
        mul_le_mul hω hprod (prod_nonneg fun p _ => Nat.cast_nonneg _) (by positivity)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hden.le)
          (Nat.cast_nonneg D)
  have hsrem :
      (∑ T ∈ FundamentalBlockEstimate.levelSubsets P D,
        |BonferroniBlocks.intersectionRemainder C (fun _ => 1) hit X g T|) ≤
      ((D : ℝ) + 1) * ((4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) * D) := by
    calc
      _ ≤ ∑ _T ∈ FundamentalBlockEstimate.levelSubsets P D,
          (4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) * D := sum_le_sum hrem
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((FundamentalBlockEstimate.levelSubsets P D).card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (level_card P hp D)
        rw [Nat.cast_add, Nat.cast_one] at hcard
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hs' := hs.trans (add_le_add le_rfl hsrem)
  have hcoef : X * ((4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M) =
      ((D : ℝ) + 1) * ((4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) * D) := by
    have hh : M / Real.sqrt M = Real.sqrt M :=
      (div_eq_iff (Real.sqrt_ne_zero'.mpr hM)).mpr (by nlinarith [Real.sq_sqrt hM.le])
    calc
      _ = ((D : ℝ) + 1) * ((4 : ℝ)^16 * (M / Real.sqrt M) * ((H.totient : ℝ) / H) * D) := by
        dsimp [X]
        ring
      _ = _ := by rw [hh]
  change |(_ : ℝ) / X - W| ≤ W * _ + _
  rw [div_sub' hX.ne', abs_div, abs_of_pos hX, div_le_iff₀ hX]
  rw [add_mul, mul_comm (_ / _) X, hcoef, mul_comm (W * _), ← mul_assoc]
  exact hs'


private def pairHits (p i j : ℕ) : ℕ :=
  if (i : ZMod p) = (j : ZMod p) then 1 else 2

private noncomputable def pairProduct (P : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (pairHits p i j : ℝ) / p)

private noncomputable def density (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

private lemma density_pos (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) : 0 < density P :=
  prod_pos fun p h => sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p h).one_lt))

private lemma pairProduct_diag (P : Finset ℕ) (i : ℕ) :
    pairProduct P i i = density P := by
  simp [pairProduct, pairHits, density, one_div]

private lemma pairProduct_nonneg (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (i j : ℕ) :
    0 ≤ pairProduct P i j := by
  apply prod_nonneg
  intro p h
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  have hpp : (0 : ℝ) < p := by linarith
  apply sub_nonneg.mpr
  rw [div_le_one hpp]
  exact (show (pairHits p i j : ℝ) ≤ 2 by simp [pairHits]; split_ifs <;> norm_num).trans hp2

private lemma pairProduct_symm (P : Finset ℕ) (i j : ℕ) :
    pairProduct P i j = pairProduct P j i := by
  apply prod_congr rfl
  intro p _
  simp only [pairHits]
  exact congrArg (fun n : ℕ => 1 - (n : ℝ) / p) (if_congr (eq_comm (a := (i : ZMod p))) rfl rfl)

private lemma pair_eq_iff_dvd {p i j : ℕ} (hij : i ≤ j) :
    (i : ZMod p) = (j : ZMod p) ↔ p ∣ j - i :=
  (ZMod.natCast_eq_natCast_iff _ _ _).trans (Nat.modEq_iff_dvd' hij)

private lemma weighted_ordered_multiples (J d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range J, ∑ j ∈ range J,
      (if i < j ∧ d ∣ j - i then (1 : ℝ) else 0)) ≤ (J : ℝ)^2 / (2 * d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi (i : ℕ) (hi : i ∈ range J) :
      (∑ j ∈ range J, (if i < j ∧ d ∣ j - i then (1 : ℝ) else 0)) ≤
        ((J : ℝ) - 1 - i) / d := by
    let T := (range J).filter (fun j => i < j ∧ d ∣ j - i)
    let f (j : ℕ) := (j - i) / d - 1
    have hf (j : ℕ) (hj : j ∈ T) : d * ((j - i) / d) = j - i := by
      exact Nat.mul_div_cancel' (mem_filter.mp hj).2.2
    have hpos (j : ℕ) (hj : j ∈ T) : 0 < (j - i) / d := by
      have hh := hf j hj
      have hh' := (mem_filter.mp hj).2.1
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hh
      omega
    have hinj : Set.InjOn f (↑T : Set ℕ) := by
      intro j hj k hk he
      change f j = f k at he
      have hq : (j - i) / d = (k - i) / d := by
        dsimp [f] at he
        have := hpos j hj
        have := hpos k hk
        omega
      have hdiff : j - i = k - i := by rw [← hf j hj, ← hf k hk, hq]
      have hji := (mem_filter.mp hj).2.1
      have hki := (mem_filter.mp hk).2.1
      omega
    have hsub : T.image f ⊆ range ((J - 1 - i) / d) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have hj' := mem_range.mp (mem_filter.mp hj).1
      have hle : (j - i) / d ≤ (J - 1 - i) / d := Nat.div_le_div_right (by omega)
      exact mem_range.mpr (by dsimp [f]; have := hpos j hj; omega)
    have hcard : T.card ≤ (J - 1 - i) / d := by
      rw [← card_image_of_injOn hinj, ← card_range ((J - 1 - i) / d)]
      exact card_le_card hsub
    have hnum : ((J - 1 - i : ℕ) : ℝ) = (J : ℝ) - 1 - i := by
      have := mem_range.mp hi
      push_cast [Nat.cast_sub (show i ≤ J - 1 by omega), Nat.cast_sub (show 1 ≤ J by omega)]
      rfl
    have hle : (((J - 1 - i) / d : ℕ) : ℝ) ≤ ((J - 1 - i : ℕ) : ℝ) / d := by
      rw [le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self (J - 1 - i) d
    rw [hnum] at hle
    have hs : (∑ j ∈ range J, (if i < j ∧ d ∣ j - i then (1 : ℝ) else 0)) = T.card := by
      simp only [T, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hs]
    exact (Nat.cast_le.mpr hcard).trans hle
  have hs : (∑ i ∈ range J, ((J : ℝ) - 1 - i)) * 2 = (J : ℝ) * ((J : ℝ) - 1) := by
    clear hi
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, Nat.cast_succ]
      simp_rw [show ∀ i : ℕ, (J : ℝ) + 1 - 1 - i = ((J : ℝ) - 1 - i) + 1 by intro; ring,
        sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      nlinarith
  refine (sum_le_sum hi).trans ?_
  rw [← sum_div, show (2 * (d : ℝ)) = d * 2 by ring, ← div_div, div_right_comm (b := (d : ℝ)) (c := 2),
    div_le_div_iff_of_pos_right hdR]
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  nlinarith

/-- Divisibility of the positive difference gives a nonnegative expansion of the pair density. -/
private lemma ordered_pair_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (J : ℕ) :
    (∑ i ∈ range J, ∑ j ∈ range J, if i < j then pairProduct P i j else 0) ≤
      (J : ℝ)^2 / 2 * density P ^ 2 := by
  let d (T : Finset ℕ) := ∏ p ∈ T, p
  let c (T : Finset ℕ) : ℝ := (∏ p ∈ T, (p : ℝ)⁻¹) * ∏ p ∈ P \ T, (1 - 2 / (p : ℝ))
  have hc (T : Finset ℕ) (hT : T ⊆ P) : 0 ≤ c T := by
    refine mul_nonneg (prod_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)) ?_
    apply prod_nonneg
    intro p hp'
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p (mem_sdiff.mp hp').1).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h2)
  have he (i j : ℕ) : (if i < j then pairProduct P i j else 0) =
      ∑ T ∈ P.powerset, c T * (if i < j ∧ d T ∣ j - i then (1 : ℝ) else 0) := by
    by_cases hij : i < j
    · simp only [if_pos hij, pairProduct]
      simp only [hij, true_and]
      have hfac (p : ℕ) : 1 - (pairHits p i j : ℝ) / p =
          (if p ∣ j-i then (p : ℝ)⁻¹ else 0) + (1 - 2 / (p : ℝ)) := by
        simp only [pairHits, pair_eq_iff_dvd hij.le]
        split_ifs <;> push_cast <;> ring
      simp_rw [hfac, Finset.prod_add]
      apply sum_congr rfl
      intro T hT
      have hdvd : d T ∣ j-i ↔ ∀ p ∈ T, p ∣ j-i := by
        refine ⟨fun h p hp => (dvd_prod_of_mem _ hp).trans h, ?_⟩
        exact Finset.prod_primes_dvd _ (fun p h => (hp p (mem_powerset.mp hT h)).prime)
      have hfactor (p : ℕ) : (if p ∣ j - i then (p : ℝ)⁻¹ else 0) =
          ((p : ℝ)⁻¹) * (if p ∣ j - i then 1 else 0) := by split_ifs <;> simp
      have hfacT : (∏ p ∈ T, (if p ∣ j - i then (p : ℝ)⁻¹ else 0)) =
          (∏ p ∈ T, (p : ℝ)⁻¹) * (if d T ∣ j - i then (1 : ℝ) else 0) := by
        simp_rw [hfactor, Finset.prod_mul_distrib]
        congr 1
        by_cases h : d T ∣ j - i
        · rw [if_pos h]
          exact prod_eq_one fun p hp => if_pos (hdvd.mp h p hp)
        · rw [if_neg h]
          have hn : ¬ ∀ p ∈ T, p ∣ j - i := fun ht => h (hdvd.mpr ht)
          push Not at hn
          obtain ⟨p,hp,hp'⟩ := hn
          exact prod_eq_zero hp (if_neg hp')
      rw [hfacT]
      dsimp [c]
      ring
    · simp [hij]
  have hm : (∑ T ∈ P.powerset, c T / (d T : ℝ)) = density P ^ 2 := by
    unfold density
    rw [← Finset.prod_pow]
    have hfac (p : ℕ) : (1 - (p : ℝ)⁻¹)^2 =
        (p : ℝ)⁻¹ * (p : ℝ)⁻¹ + (1 - 2 / (p : ℝ)) := by
      rw [div_eq_mul_inv]
      ring
    simp_rw [hfac, Finset.prod_add]
    apply sum_congr rfl
    intro T _
    simp only [c, d, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [div_eq_mul_inv]
    ring
  simp_rw [he]
  simp_rw [sum_comm (s := range J) (t := P.powerset)]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ T ∈ P.powerset, c T * ((J : ℝ)^2 / (2 * (d T : ℝ))) := by
      apply sum_le_sum
      intro T hT
      exact mul_le_mul_of_nonneg_left (weighted_ordered_multiples J (d T)
        (prime_pos_prod T fun p h => hp p (mem_powerset.mp hT h))) (hc T (mem_powerset.mp hT))
    _ = _ := by
      rw [← hm, mul_sum]
      exact sum_congr rfl fun T _ => by rw [← div_div]; ring

private lemma total_pair_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (J : ℕ) :
    (∑ i ∈ range J, ∑ j ∈ range J, pairProduct P i j) ≤
      (J : ℝ)^2 * density P ^ 2 + J * density P := by
  have hsplit (i j : ℕ) : pairProduct P i j =
      (if i < j then pairProduct P i j else 0) +
      (if j < i then pairProduct P j i else 0) +
      (if i = j then density P else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [pairProduct_diag]
    · simp [h, h.ne', not_lt_of_gt h, pairProduct_symm P i j]
  have hdiag : (∑ i ∈ range J, ∑ j ∈ range J, if i = j then density P else 0) =
      (J : ℝ) * density P := by
    calc
      _ = ∑ _i ∈ range J, density P := sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  conv_lhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [hsplit]
  simp only [sum_add_distrib]
  rw [hdiag, sum_comm (f := fun i j => if j < i then pairProduct P j i else 0)]
  have h := ordered_pair_product P hp J
  linarith


private lemma nonzero_of_coprime {q p : ℕ} (hp : p.Prime) (hq : q.Coprime p) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact (hp.coprime_iff_not_dvd.mp hq.symm) ((ZMod.natCast_eq_zero_iff _ _).mp h)

private def roots (p i j : ℕ) (c s : ZMod p) : Finset (ZMod p) :=
  {c - s * (i : ZMod p), c - s * (j : ZMod p)}

private lemma roots_card {p i j : ℕ} [Fact p.Prime] (c s : ZMod p) (hs : s ≠ 0) :
    (roots p i j c s).card = pairHits p i j := by
  have heq : c - s * (i : ZMod p) = c - s * (j : ZMod p) ↔ (i : ZMod p) = (j : ZMod p) :=
    ⟨fun h => mul_left_cancel₀ hs (sub_right_inj.mp h), fun h => by rw [h]⟩
  by_cases h : (i : ZMod p) = (j : ZMod p)
  · simp [roots, pairHits, h]
  · have hn := heq.not.mpr h
    simp [roots, pairHits, h, hn]

private lemma roots_iff {p i j : ℕ} (c s r : ZMod p) :
    r ∉ roots p i j c s ↔ r + s * (i : ZMod p) ≠ c ∧ r + s * (j : ZMod p) ≠ c := by
  simp [roots, ← eq_sub_iff_add_eq]

private lemma model_m_sieve (H : ℕ) (hH : 0 < H) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hdis : Disjoint P H.primeFactors)
    (V m : ℕ) (hV : 2 ≤ V) (hm : 20000 ≤ m) (hsize : ∀ p ∈ P, p ≤ V)
    (i j : ℕ) (E : ∀ p : ℕ, Finset (ZMod p)) (hE : ∀ p ∈ P, (E p).card = pairHits p i j)
    (x M : ℝ) (hHM : (H : ℝ) ≤ M) :
    let D := V ^ (12 * (m + 1))
    let X := M * ((H.totient : ℝ) / H)
    |(((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ P, (n : ZMod p) ∉ E p).card : ℝ) / X -
          pairProduct P i j| ≤
      pairProduct P i j * Real.exp (-(m : ℝ) / 2) +
        (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M := by
  dsimp only
  by_cases hlarge : 2 ∈ P ∧ (E 2).card > 1
  · have hcard : (E 2).card = 2 := by
      have hh := hE 2 hlarge.1
      unfold pairHits at hh
      split_ifs at hh <;> omega
    have hu : E 2 = univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    have hnone : (Ico ⌈x⌉ ⌈x+M⌉).filter (fun n : ℤ =>
        n.natAbs.Coprime H ∧ ∀ p ∈ P, (n : ZMod p) ∉ E p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hc := (mem_filter.mp hn).2.2 2 hlarge.1
      simp [hu] at hc
    have hzero : pairProduct P i j = 0 := by
      apply prod_eq_zero hlarge.1
      rw [← hE 2 hlarge.1, hcard]
      norm_num
    rw [hnone, hzero]
    simp only [card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero, zero_mul, zero_add]
    positivity
  · have he2 : 2 ∈ P → (E 2).card ≤ 1 := fun hh => le_of_not_gt fun h => hlarge ⟨hh,h⟩
    have hs := m_sieve H hH P hp hdis V m hV hm hsize E (fun p h => by
      rw [hE p h]; unfold pairHits; split_ifs <;> omega) he2 x M hHM
    have he : (∏ p ∈ P, (1 - (E p).card / (p : ℝ))) = pairProduct P i j :=
      prod_congr rfl fun p h => by rw [hE p h]
    simpa only [he] using hs

private def goodRoots (p i j : ℕ) (c s : ZMod p) : Finset (ZMod p) :=
  if hp : p.Prime then
    let : NeZero p := ⟨hp.ne_zero⟩
    univ \ roots p i j c s
  else ∅

private lemma mem_goodRoots {p i j : ℕ} (hp : p.Prime) (c s r : ZMod p) :
    r ∈ goodRoots p i j c s ↔ r + s * (i : ZMod p) ≠ c ∧ r + s * (j : ZMod p) ≠ c := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp [goodRoots, hp, roots_iff]

private lemma goodRoots_card {p i j : ℕ} (hp : p.Prime) (c s : ZMod p) (hs : s ≠ 0) :
    (goodRoots p i j c s).card = p - pairHits p i j := by
  let : Fact p.Prime := ⟨hp⟩
  rw [goodRoots, dif_pos hp, card_sdiff_of_subset (subset_univ _),
    card_univ, ZMod.card, roots_card c s hs]

private lemma filter_affine_pair_card (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (i j : ℕ) (c s : ∀ p : ℕ, ZMod p) (hs : ∀ p ∈ P, s p ≠ 0) :
    (((range (∏ p ∈ P,p)).filter (fun k =>
      (∀ p ∈ P, (k : ZMod p) + s p * (i : ZMod p) ≠ c p) ∧
      (∀ p ∈ P, (k : ZMod p) + s p * (j : ZMod p) ≠ c p))).card : ℝ) =
    (∏ p ∈ P, p : ℕ) * pairProduct P i j := by
  have heq : (range (∏ p ∈ P,p)).filter (fun k =>
      (∀ p ∈ P, (k : ZMod p) + s p * (i : ZMod p) ≠ c p) ∧
      (∀ p ∈ P, (k : ZMod p) + s p * (j : ZMod p) ≠ c p)) =
      (range (∏ p ∈ P,p)).filter (fun k =>
        ∀ p ∈ P, (k : ZMod p) ∈ goodRoots p i j (c p) (s p)) := by
    ext k
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1,h2⟩ p hp'
      exact (mem_goodRoots (hp p hp') _ _ _).mpr ⟨h1 p hp',h2 p hp'⟩
    · intro h
      exact ⟨fun p hp' => ((mem_goodRoots (hp p hp') _ _ _).mp (h p hp')).1,
        fun p hp' => ((mem_goodRoots (hp p hp') _ _ _).mp (h p hp')).2⟩
  rw [heq, crt_nat_range P hp]
  push_cast
  rw [pairProduct, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p h
  rw [goodRoots_card (hp p h) _ _ (hs p h), Nat.cast_sub]
  · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p h).ne_zero
    field_simp
  · unfold pairHits
    split_ifs <;> have := (hp p h).two_le <;> omega

private lemma multiplicative_root {p : ℕ} [Fact p.Prime] (m h u q δ : ZMod p)
    (huq : u * q ≠ 0) (i : ℕ) :
    u * q * (m + h * (i : ZMod p)) ≠ δ ↔
      m ≠ δ / (u * q) - h * (i : ZMod p) := by
  apply not_congr
  rw [eq_sub_iff_add_eq, eq_div_iff huq, mul_comm (m + h * (i : ZMod p))]


private lemma real_card_filter {α : Type*} (U : Finset α) (f : α → Prop) [DecidablePred f] :
    (((U.filter f).card : ℝ)) = ∑ x ∈ U, if f x then (1 : ℝ) else 0 := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma card_model {α β γ : Type*} (M : Finset α) (U : Finset β) (K : Finset γ)
    (A : α → γ → Prop) (B : α → β → Prop) (c : ℝ)
    (hc : ∀ m ∈ M, ((K.filter (A m)).card : ℝ) = c) :
    (((M ×ˢ (U ×ˢ K)).filter fun v => A v.1 v.2.2 ∧ B v.1 v.2.1).card : ℝ) =
      c * ∑ u ∈ U, ((M.filter fun m => B m u).card : ℝ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
  have hpoint (m : α) (hm : m ∈ M) (u : β) :
      (∑ k ∈ K, if A m k ∧ B m u then (1 : ℝ) else 0) =
        c * (if B m u then (1 : ℝ) else 0) := by
    by_cases hb : B m u
    · simp only [hb, and_true, if_true, mul_one]
      calc
        _ = ((K.filter (A m)).card : ℝ) := (real_card_filter K (A m)).symm
        _ = _ := hc m hm
    · simp [hb]
  calc
    _ = ∑ m ∈ M, ∑ u ∈ U, c * (if B m u then (1 : ℝ) else 0) :=
      sum_congr rfl fun m hm => sum_congr rfl fun u _ => hpoint m hm u
    _ = _ := by rw [sum_comm]; simp_rw [← mul_sum]


private lemma pairProduct_le_one (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (i j : ℕ) :
    pairProduct P i j ≤ 1 := by
  apply prod_le_one
  · intro p h
    have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr (hp p h).pos
    rw [sub_nonneg, div_le_one hpp]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact (show (pairHits p i j : ℝ) ≤ 2 by simp [pairHits]; split_ifs <;> norm_num).trans hp2
  · intro p h
    have : 0 ≤ (pairHits p i j : ℝ) / p := by positivity
    linarith

private lemma normalize_pair_count (h φ M d0 d1 W T : ℝ)
    (hh : h ≠ 0) (hφ : φ ≠ 0) (hM : M ≠ 0) (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) :
    (d0 * W * T) * (h / (φ * M * d0 * d1)) = W * (T / (M * (φ / h)) / d1) := by
  field_simp

set_option maxHeartbeats 1500000 in
/-- Average over the unrestricted residues first and sieve the integer interval for each unit. -/
private lemma joint_pair (V m H qA : ℕ) (hV : 2 ≤ V) (hm : 20000 ≤ m)
    (hH : 0 < H) (C0 : ℤ) (hC : Int.gcd C0 (H : ℤ) = 1)
    (β δ : ∀ p : ℕ, ZMod p) (x M : ℝ) (hHM : (H : ℝ) ≤ M) :
    let P := Nat.primesLE V
    let Q0 := P.filter (· ∣ H)
    let Q1 := P.filter (fun t => ¬t ∣ H)
    let d0 := ∏ t ∈ Q0, t
    let d1 := ∏ t ∈ Q1, t
    (∀ p ∈ Q1, qA.Coprime p) →
    let U := ((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ => n.natAbs.Coprime H) ×ˢ
      (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
    let aw := (H : ℝ) / ((H.totient : ℝ) * M * (d0 : ℝ) * (d1.totient : ℝ))
    let surv := fun (j : ℕ) (v : ℤ × ℕ × ℕ) =>
      (∀ t ∈ Q0, (v.2.2 : ZMod t) + (C0 : ZMod t) * (v.1 : ZMod t)⁻¹ * (j : ZMod t) ≠ β t) ∧
      (∀ t ∈ Q1, (v.2.1 : ZMod t) * (qA : ZMod t) *
        ((v.1 : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
    let D := V ^ (12 * (m + 1))
    ∀ i j : ℕ,
    |(((U.filter fun v => surv i v ∧ surv j v).card : ℝ) * aw) - pairProduct P i j| ≤
      pairProduct P i j * Real.exp (-(m : ℝ) / 2) +
        (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M := by
  intro P Q0 Q1 d0 d1 hqA U aw surv D i j
  let C := (Ico ⌈x⌉ ⌈x+M⌉).filter (fun n : ℤ => n.natAbs.Coprime H)
  let F := (range d1).filter (fun u => u.Coprime d1)
  let X := M * ((H.totient : ℝ) / H)
  let W0 := pairProduct Q0 i j
  let W1 := pairProduct Q1 i j
  let er := (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M
  let e := Real.exp (-(m : ℝ) / 2)
  let A (n : ℤ) (k : ℕ) :=
    (∀ t ∈ Q0, (k : ZMod t) + (C0 : ZMod t) * (n : ZMod t)⁻¹ * (i : ZMod t) ≠ β t) ∧
    (∀ t ∈ Q0, (k : ZMod t) + (C0 : ZMod t) * (n : ZMod t)⁻¹ * (j : ZMod t) ≠ β t)
  let B (n : ℤ) (u : ℕ) :=
    (∀ t ∈ Q1, (u : ZMod t) * (qA : ZMod t) *
        ((n : ZMod t) + (H : ZMod t) * (i : ZMod t)) ≠ δ t) ∧
    (∀ t ∈ Q1, (u : ZMod t) * (qA : ZMod t) *
        ((n : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
  have hp0 (p : ℕ) (h : p ∈ Q0) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hp1 (p : ℕ) (h : p ∈ Q1) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hM : 0 < M := (Nat.cast_pos.mpr hH).trans_le hHM
  have hd0 : (0 : ℝ) < d0 := Nat.cast_pos.mpr (prime_pos_prod Q0 hp0)
  have hd1 : (0 : ℝ) < d1.totient := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (prime_pos_prod Q1 hp1))
  have hX : 0 < X := mul_pos hM (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hH)) (Nat.cast_pos.mpr hH))
  have hF : F.card = d1.totient := by simp [F, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hcA (n : ℤ) (hn : n ∈ C) :
      ((@Finset.filter ℕ (A n) (Classical.decPred _) (range d0)).card : ℝ) = d0 * W0 := by
    have hs (p : ℕ) (hp : p ∈ Q0) : (C0 : ZMod p) * (n : ZMod p)⁻¹ ≠ 0 := by
      let : Fact p.Prime := ⟨hp0 p hp⟩
      have hpH : p ∈ H.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp0 p hp,(mem_filter.mp hp).2,hH.ne'⟩
      have hC0 : C0.natAbs.Coprime H := by simpa [Int.gcd_def, Nat.Coprime] using hC
      exact mul_ne_zero ((coprime_iff_residues H hH.ne' C0).mp hC0 _ hpH)
        (inv_ne_zero ((coprime_iff_residues H hH.ne' n).mp (mem_filter.mp hn).2 _ hpH))
    have hh := filter_affine_pair_card Q0 hp0 i j β (fun p => (C0 : ZMod p) * (n : ZMod p)⁻¹) hs
    convert hh using 1
    congr 2
    ext k
    simp only [mem_filter, A, d0]
  let Bset (u : ℕ) := @Finset.filter ℤ (fun n => B n u) (Classical.decPred _) C
  have hcB (u : ℕ) (hu : u ∈ F) :
      |(((Bset u).card : ℝ) / X) - W1| ≤ W1 * e + er := by
    let E (p : ℕ) := roots p i j (δ p * (((u : ZMod p) * (qA : ZMod p))⁻¹)) (H : ZMod p)
    have hnp (p : ℕ) (hp : p ∈ Q1) : (H : ZMod p) ≠ 0 :=
      fun h => (mem_filter.mp hp).2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hE (p : ℕ) (hp : p ∈ Q1) : (E p).card = pairHits p i j := by
      let : Fact p.Prime := ⟨hp1 p hp⟩
      exact roots_card _ _ (hnp p hp)
    have hn (n : ℤ) : B n u ↔ ∀ p ∈ Q1, (n : ZMod p) ∉ E p := by
      have hloc (p : ℕ) (hp : p ∈ Q1) (k : ℕ) :
          (u : ZMod p) * (qA : ZMod p) * ((n : ZMod p) + (H : ZMod p) * (k : ZMod p)) ≠ δ p ↔
          (n : ZMod p) ≠ δ p * (((u : ZMod p) * (qA : ZMod p))⁻¹) - (H : ZMod p) * (k : ZMod p) := by
        let : Fact p.Prime := ⟨hp1 p hp⟩
        have hucop : u.Coprime p := (mem_filter.mp hu).2.of_dvd_right (dvd_prod_of_mem _ hp)
        simpa only [div_eq_mul_inv] using
          multiplicative_root (n : ZMod p) (H : ZMod p) (u : ZMod p) (qA : ZMod p) (δ p)
            (mul_ne_zero (nonzero_of_coprime (hp1 p hp) hucop)
              (nonzero_of_coprime (hp1 p hp) (hqA p hp))) k
      have heq (p : ℕ) : (n : ZMod p) ∉ E p ↔
          (n : ZMod p) ≠ δ p * (((u : ZMod p) * (qA : ZMod p))⁻¹) - (H : ZMod p) * (i : ZMod p) ∧
          (n : ZMod p) ≠ δ p * (((u : ZMod p) * (qA : ZMod p))⁻¹) - (H : ZMod p) * (j : ZMod p) := by
        simp [E, roots]
      constructor
      · rintro ⟨h1,h2⟩ p hp
        exact (heq p).mpr ⟨(hloc p hp i).mp (h1 p hp), (hloc p hp j).mp (h2 p hp)⟩
      · intro hh
        exact ⟨fun p hp => (hloc p hp i).mpr ((heq p).mp (hh p hp)).1,
          fun p hp => (hloc p hp j).mpr ((heq p).mp (hh p hp)).2⟩
    have hdis : Disjoint Q1 H.primeFactors := disjoint_left.mpr fun p hp hh =>
      (mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors hh)
    have hh := model_m_sieve H hH Q1 hp1 hdis V m hV hm
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1) i j E hE x M hHM
    simpa only [Bset, C, hn, filter_filter] using hh
  have hcard : ((U.filter fun v => surv i v ∧ surv j v).card : ℝ) =
      d0 * W0 * ∑ u ∈ F, ((Bset u).card : ℝ) := by
    have hf : (U.filter fun v => surv i v ∧ surv j v) =
        (C ×ˢ (F ×ˢ range d0)).filter (fun v => A v.1 v.2.2 ∧ B v.1 v.2.1) := by
      ext v
      simp only [U, C, F, surv, A, B, mem_filter]
      tauto
    rw [hf]
    convert (card_model C F (range d0) A B (d0 * W0) hcA) using 1
    apply congrArg (fun S : Finset (ℤ × ℕ × ℕ) => (S.card : ℝ))
    ext v
    simp only [mem_filter]
  have hW : pairProduct P i j = W0 * W1 := by
    exact (prod_filter_mul_prod_filter_not P (· ∣ H) (fun p => 1 - (pairHits p i j : ℝ) / p)).symm
  let Y : ℝ := (∑ u ∈ F, ((Bset u).card : ℝ) / X) / (d1.totient : ℝ)
  have hY : |Y - W1| ≤ W1 * e + er := by
    have heq : Y - W1 =
        (∑ u ∈ F, (((Bset u).card : ℝ) / X - W1)) / (d1.totient : ℝ) := by
      dsimp [Y]
      rw [sum_sub_distrib, sum_const, hF, nsmul_eq_mul]
      field_simp [hd1.ne']
    rw [heq, abs_div, abs_of_pos hd1, div_le_iff₀ hd1]
    calc
      _ ≤ ∑ u ∈ F, |(((Bset u).card : ℝ) / X - W1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ F, (W1 * e + er) := sum_le_sum hcB
      _ = _ := by rw [sum_const, hF, nsmul_eq_mul, mul_comm]
  have hYeq : ((U.filter fun v => surv i v ∧ surv j v).card : ℝ) * aw = W0 * Y := by
    rw [hcard]
    dsimp only [Y]
    rw [← sum_div]
    let T : ℝ := ∑ u ∈ F, ((Bset u).card : ℝ)
    change ((d0 : ℝ) * W0 * T) * ((H : ℝ) / ((H.totient : ℝ) * M * (d0 : ℝ) * d1.totient)) =
      W0 * (T / (M * ((H.totient : ℝ) / H)) / (d1.totient : ℝ))
    have hpos : (0 : ℝ) < H.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hH)
    exact normalize_pair_count _ _ _ _ _ _ _ (Nat.cast_ne_zero.mpr hH.ne')
      hpos.ne' hM.ne' hd0.ne' hd1.ne'
  have hW0 := pairProduct_nonneg Q0 hp0 i j
  have hW01 := pairProduct_le_one Q0 hp0 i j
  rw [hYeq, hW, ← mul_sub, abs_mul, abs_of_nonneg hW0]
  calc
    _ ≤ W0 * (W1 * e + er) := mul_le_mul_of_nonneg_left hY hW0
    _ ≤ W0 * W1 * e + er := by
      have he0 : 0 ≤ er := by dsimp [er]; positivity
      have hh := mul_le_mul_of_nonneg_right hW01 he0
      linarith



private lemma small_chebyshev {α : Type*} (U : Finset α) (surv : ℕ → α → Prop)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (J : ℕ) (hJ : 0 < J)
    (aw r η τ : ℝ) (haw : 0 ≤ aw) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hη : 0 < η) (hτ : 9 * r ≤ τ * η ^ 2)
    (hdiag : 1 ≤ r * ((J : ℝ) * density P))
    (hmass : (U.card : ℝ) * aw ≤ 1 + r)
    (hpair : ∀ i j : ℕ, |(((U.filter fun x => surv i x ∧ surv j x).card : ℝ) * aw) -
      pairProduct P i j| ≤ r * pairProduct P i j + r * density P ^ 2) :
    (((U.filter fun x => η * ((J : ℝ) * density P) ≤
      |(((range J).filter fun j => surv j x).card : ℝ) - (J : ℝ) * density P|).card : ℝ)) * aw ≤ τ := by
  let V := density P
  let μ : ℝ := (J : ℝ) * V
  let N (x : α) : ℝ := ((range J).filter fun j => surv j x).card
  let L (i j : ℕ) : ℝ := ((U.filter fun x => surv i x ∧ surv j x).card : ℝ) * aw
  have hV : 0 < V := density_pos P hp
  have hV1 : V ≤ 1 := by
    simpa only [pairProduct_diag] using pairProduct_le_one P hp 0 0
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hJ) hV
  have hL1 (i : ℕ) : (1 - 2 * r) * V ≤ L i i := by
    have hh := (abs_le.mp (hpair i i)).1
    change -(r * pairProduct P i i + r * V^2) ≤ L i i - pairProduct P i i at hh
    rw [pairProduct_diag] at hh
    have hVs : V^2 ≤ V := by nlinarith
    have hh' := mul_le_mul_of_nonneg_left hVs hr
    change -(r * V + r * V^2) ≤ L i i - V at hh
    linarith
  have hL2 (i j : ℕ) : L i j ≤ (1 + r) * pairProduct P i j + r * V^2 := by
    have hh := (abs_le.mp (hpair i j)).2
    change L i j - pairProduct P i j ≤ r * pairProduct P i j + r * V^2 at hh
    linarith
  have hfirst : (1 - 2 * r) * μ ≤ (∑ x ∈ U, N x) * aw := by
    have heq : (∑ x ∈ U, N x) * aw = ∑ i ∈ range J, L i i := by
      simp only [N, L, and_self, real_card_filter]
      rw [sum_comm]
      rw [sum_mul]
    rw [heq]
    calc
      _ = ∑ _i ∈ range J, (1 - 2 * r) * V := by simp [μ]; ring
      _ ≤ _ := sum_le_sum fun i _ => hL1 i
  have hsecond : (∑ x ∈ U, N x ^ 2) * aw ≤ (1 + 4 * r) * μ ^ 2 := by
    have hs (x : α) : N x ^ 2 =
        ∑ i ∈ range J, ∑ j ∈ range J, if surv i x ∧ surv j x then (1 : ℝ) else 0 := by
      unfold N
      simp only [real_card_filter, pow_two, sum_mul, mul_sum, ind]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
    have heq : (∑ x ∈ U, N x ^ 2) * aw = ∑ i ∈ range J, ∑ j ∈ range J, L i j := by
      simp only [hs, L, real_card_filter]
      rw [sum_comm]
      simp_rw [sum_comm (s := U) (t := range J), sum_mul]
    rw [heq]
    have hprod := total_pair_product P hp J
    have hμeq : μ ^ 2 = (J : ℝ)^2 * V^2 := by dsimp [μ]; ring
    have hprod' : (∑ i ∈ range J, ∑ j ∈ range J, pairProduct P i j) ≤ μ^2 + μ := by
      simpa only [hμeq, μ, V] using hprod
    have hd : μ ≤ r * μ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hdiag hμ.le
      change 1 * μ ≤ (r * μ) * μ at hh
      nlinarith only [hh]
    have hcoeff : (1 + r) * (1 + r) + r ≤ 1 + 4 * r := by nlinarith
    calc
      _ ≤ ∑ i ∈ range J, ∑ j ∈ range J, ((1 + r) * pairProduct P i j + r * V^2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hL2 i j
      _ = (1 + r) * (∑ i ∈ range J, ∑ j ∈ range J, pairProduct P i j) + r * μ ^ 2 := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hμeq]
        ring
      _ ≤ (1 + r) * (μ ^ 2 + μ) + r * μ ^ 2 := by gcongr
      _ ≤ ((1 + r) * (1 + r) + r) * μ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + r by linarith)
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hc : (∑ x ∈ U, (N x - μ)^2) * aw ≤ 9 * r * μ^2 := by
    have heq : (∑ x ∈ U, (N x - μ)^2) * aw =
        (∑ x ∈ U, N x ^ 2) * aw - 2 * μ * ((∑ x ∈ U, N x) * aw) +
          ((U.card : ℝ) * aw) * μ^2 := by
      have hexp (x : α) : (N x - μ)^2 = N x^2 - (2 * μ) * N x + μ^2 := by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul]
      ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 * μ by positivity)
    have h0 := mul_le_mul_of_nonneg_right hmass (sq_nonneg μ)
    linarith
  let Bad := U.filter fun x => η * μ ≤ |N x - μ|
  have hmark : (Bad.card : ℝ) * (η * μ)^2 ≤ ∑ x ∈ U, (N x - μ)^2 := by
    calc
      _ = ∑ _x ∈ Bad, (η * μ)^2 := by simp
      _ ≤ ∑ x ∈ Bad, (N x - μ)^2 := by
        apply sum_le_sum
        intro x hx
        have hb := (mem_filter.mp hx).2
        apply sq_le_sq.mpr
        exact (abs_of_pos (mul_pos hη hμ)).symm ▸ hb
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hout : ((Bad.card : ℝ) * aw) * (η * μ)^2 ≤ τ * (η * μ)^2 := by
    have hh := (mul_le_mul_of_nonneg_right hmark haw).trans hc
    have hτ' := mul_le_mul_of_nonneg_right hτ (sq_nonneg μ)
    linarith
  exact le_of_mul_le_mul_right hout (sq_pos_of_pos (mul_pos hη hμ))

private lemma model_mass (V m H : ℕ) (hV : 2 ≤ V) (hH : 0 < H) (x M : ℝ)
    (hHM : (H : ℝ) ≤ M) :
    let P := Nat.primesLE V
    let d0 := ∏ t ∈ P.filter (· ∣ H), t
    let d1 := ∏ t ∈ P.filter (fun t => ¬t ∣ H), t
    let U := ((Ico ⌈x⌉ ⌈x+M⌉).filter fun n : ℤ => n.natAbs.Coprime H) ×ˢ
      (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
    let aw := (H : ℝ) / ((H.totient : ℝ) * M * (d0 : ℝ) * (d1.totient : ℝ))
    let D := V ^ (12 * (m + 1))
    |(U.card : ℝ) * aw - 1| ≤
      (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M := by
  intro P d0 d1 U aw D
  let C := (Ico ⌈x⌉ ⌈x+M⌉).filter (fun n : ℤ => n.natAbs.Coprime H)
  let X := M * ((H.totient : ℝ) / H)
  have hM : 0 < M := (Nat.cast_pos.mpr hH).trans_le hHM
  have hφ : (0 : ℝ) < H.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hH)
  have hX : 0 < X := mul_pos hM (div_pos hφ (Nat.cast_pos.mpr hH))
  have hd0 : (0 : ℝ) < d0 := Nat.cast_pos.mpr (prime_pos_prod _ (fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2))
  have hd1 : (0 : ℝ) < d1.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (prime_pos_prod _ fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2))
  have heq : (U.card : ℝ) * aw = (C.card : ℝ) / X := by
    have hc : U.card = C.card * (d1.totient * d0) := by
      simp [U, C, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    rw [hc]
    push_cast
    dsimp [aw, X]
    field_simp [hd0.ne', hd1.ne', hφ.ne', hM.ne', Nat.cast_ne_zero.mpr hH.ne']
  have he := coprime_interval_error H hH.ne' ∅ (by simp) (by simp)
    (fun _ => ∅) x M hM.le
  have he' : |(C.card : ℝ) - X| ≤ (2 : ℝ)^H.primeFactors.card := by simpa [C,X] using he
  rw [heq, div_sub_one hX.ne', abs_div, abs_of_pos hX]
  apply (div_le_iff₀ hX).mpr
  have hs := Real.sqrt_le_sqrt hHM
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_pow _ _ (by omega : 0 < V)
  have hco : (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M * X =
      (4 : ℝ)^16 * ((D : ℝ) + 1) * D * Real.sqrt M * ((H.totient : ℝ) / H) := by
    have hh : M / Real.sqrt M = Real.sqrt M :=
      (div_eq_iff (Real.sqrt_ne_zero'.mpr hM)).mpr (by nlinarith [Real.sq_sqrt hM.le])
    calc
      _ = (4 : ℝ)^16 * ((D : ℝ) + 1) * D * (M / Real.sqrt M) * ((H.totient : ℝ) / H) := by
        dsimp [X]
        ring
      _ = _ := by rw [hh]
  rw [hco]
  refine he'.trans ((omega_totient_bound H hH).trans ?_)
  calc
    _ ≤ (4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ((D : ℝ) + 1) * D by nlinarith)
        (show 0 ≤ (4 : ℝ)^16 * Real.sqrt M * ((H.totient : ℝ) / H) by positivity)
      linarith


private lemma square_index_bound (b : ℕ) : (b + 1)^2 ≤ 9 * 2^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    by_cases h : b < 2
    · interval_cases b <;> norm_num
    · have h' : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ 2 * (b + 1)^2 := by nlinarith
        _ ≤ 2 * (9 * 2^b) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ]; ring

private lemma density_eventually_ge (b : ℝ) (hb : 0 < b) :
    ∀ᶠ w : ℝ in atTop, w ^ (-b) ≤ density (Nat.primesLE ⌊w⌋₊) := by
  let c : ℝ := 4596
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (18 * c^2 / b^2)] with w hw hbig
  let V := ⌊w⌋₊
  let P := Nat.primesLE V
  let B := PrimeDensityBlocks.lastBlock V
  have hw0 : 0 < w := by linarith
  have hV : 2 ≤ V := (Nat.le_floor_iff hw0.le).mpr (by exact_mod_cast hw)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp h).2
  have hsize (p : ℕ) (h : p ∈ P) : p ≤ V := (Nat.mem_primesLE.mp h).1
  let g (p : ℕ) : ℝ := (p : ℝ)⁻¹
  have hl (j : ℕ) : exp (-c) ≤ ∏ p ∈ PrimeDensityBlocks.primeBlock P j, (1 - g p) := by
    rw [show -c = -3 * (1532 : ℝ) by norm_num [c]]
    refine BonferroniDensity.exp_neg_three_mul_le_eulerProduct _ _ ?_ ?_ (A := 1532) ?_
    · intro p h
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · intro p h
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p (mem_inter.mp h).1).two_le
      have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
      linarith
    · apply PrimeDensityBlocks.primeBlock_density_sum_le
      intro p h
      change (p : ℝ)⁻¹ ≤ 2 / (p : ℝ)
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hEuler : exp (-c * ((B : ℝ) + 1)) ≤ density P := by
    have hh := prod_le_prod
      (s := PrimeDensityBlocks.blockIndices V) (fun _ _ => (exp_pos (-c)).le)
      (fun j _ => hl j)
    rw [← prod_biUnion (PrimeDensityBlocks.primeBlock_pairwise V P),
      PrimeDensityBlocks.primeBlock_union V P hp hsize, prod_const,
      PrimeDensityBlocks.blockIndices, card_range, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one] at hh
    simpa only [B, g, density, mul_comm] using hh
  have hpw : (2 : ℝ) ^ (2 ^ B : ℕ) ≤ w := by
    have h := PrimeDensityBlocks.lastBlock_lower_le V hV
    have h' : (2 : ℝ) ^ (2 ^ B : ℕ) ≤ (V : ℝ) := by exact_mod_cast h
    exact h'.trans (Nat.floor_le hw0.le)
  have hlw := Real.log_le_log (by positivity) hpw
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlw
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hsq : ((B : ℝ) + 1)^2 ≤ 18 * Real.log w := by
    have h := square_index_bound B
    have h' : ((B : ℝ) + 1)^2 ≤ 9 * (2 : ℝ)^B := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (2 : ℝ)^B by positivity)
    linarith
  have hbL : 18 * c^2 ≤ b^2 * log w := by
    have := (div_le_iff₀ (sq_pos_of_pos hb)).mp hbig
    linarith
  have hlog0 : 0 ≤ Real.log w := log_nonneg (by linarith)
  have hLin : c * ((B : ℝ) + 1) ≤ b * Real.log w := by
    apply le_of_sq_le_sq _ (mul_nonneg hb.le hlog0)
    calc
      _ = c^2 * ((B : ℝ) + 1)^2 := by ring
      _ ≤ c^2 * (18 * log w) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (18 * c^2) * log w := by ring
      _ ≤ (b^2 * log w) * log w := mul_le_mul_of_nonneg_right hbL hlog0
      _ = _ := by ring
  change w ^ (-b) ≤ density P
  rw [Real.rpow_def_of_pos hw0]
  exact (Real.exp_le_exp.mpr (by linarith)).trans hEuler

private lemma error_at_length (K : ℕ) (w ξ r M : ℝ) (hw : 2 ≤ w) (hξ : 0 < ξ) (hr : 0 < r)
    (hbig : 2 * (4 : ℝ)^16 ≤ r * Real.sqrt ξ * w^2)
    (hM : ξ * w ^ ((4 * K + 8 : ℕ) : ℝ) ≤ M) :
    let D := ⌊w⌋₊ ^ K
    (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt M ≤ r * (w⁻¹)^2 := by
  intro D
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hd : (D : ℝ) ≤ w^K := by
    dsimp [D]
    push_cast
    gcongr
    exact Nat.floor_le hw0.le
  have hwK : (1 : ℝ) ≤ w^K := one_le_pow₀ hw1
  have hξs : 0 < Real.sqrt ξ := Real.sqrt_pos_of_pos hξ
  have hMs : Real.sqrt ξ * w^(2*K+4) ≤ Real.sqrt M := by
    have hMp : ξ * (w^(2*K+4))^2 ≤ M := by
      simpa only [Real.rpow_natCast, show 4*K+8 = (2*K+4)*2 by omega, pow_mul] using hM
    simpa only [Real.sqrt_mul hξ.le, Real.sqrt_sq (show 0 ≤ w^(2*K+4) by positivity)]
      using Real.sqrt_le_sqrt hMp
  have hden : 0 < Real.sqrt M := (by positivity : 0 < Real.sqrt ξ * w^(2*K+4)).trans_le hMs
  have hnum : (4 : ℝ)^16 * ((D : ℝ) + 1) * D ≤ 2 * (4 : ℝ)^16 * (w^K)^2 := by
    have hD1 : (D : ℝ) + 1 ≤ 2 * w^K := by linarith
    calc
      _ ≤ (4 : ℝ)^16 * (2 * w^K) * w^K := by gcongr
      _ = _ := by ring
  apply (div_le_iff₀ hden).mpr
  refine hnum.trans ?_
  have hmul := mul_le_mul_of_nonneg_right hbig (show 0 ≤ (w^K)^2 by positivity)
  have heq : r * Real.sqrt ξ * w^2 * (w^K)^2 =
      r * (w⁻¹)^2 * (Real.sqrt ξ * w^(2*K+4)) := by
    rw [show 2*K+4 = K*2+4 by omega, pow_add, pow_mul]
    field_simp [hw0.ne']
  rw [heq] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left hMs (by positivity))

open OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

theorem prove_h2 : H2 := by
  intro a η τ ha hη hτ
  let r : ℝ := min 1 (τ * η^2 / 9)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrτ : 9*r ≤ τ*η^2 := by linarith [min_le_right (1 : ℝ) (τ * η^2 / 9)]
  obtain ⟨m, hm⟩ := exists_nat_ge (max (20000 : ℝ) (-2 * Real.log r))
  have hm0 : 20000 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hme : Real.exp (-(m : ℝ)/2) ≤ r := by
    rw [← Real.exp_log hr, Real.exp_le_exp]
    linarith [(le_max_right (20000 : ℝ) (-2 * Real.log r)).trans hm]
  let K := 12 * (m + 1)
  refine ⟨((4*K+8 : ℕ) : ℝ), by positivity, ?_⟩
  intro ξ hξ
  let b := min (a/2) 1
  have hb : 0 < b := lt_min (by positivity) zero_lt_one
  have hab : 0 < a - b := by linarith [min_le_left (a/2) (1 : ℝ)]
  have hsqrtξ := Real.sqrt_pos_of_pos hξ
  filter_upwards [eventually_ge_atTop (2 : ℝ), density_eventually_ge b hb,
    (tendsto_rpow_atTop hab).eventually_ge_atTop (1/r),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop
      (2 * (4 : ℝ)^16 / (r * Real.sqrt ξ))] with w hw hV hJdiag hbig
  refine ⟨hw, ?_⟩
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hbig' : 2 * (4 : ℝ)^16 ≤ r * Real.sqrt ξ * w^2 := by
    have hh := (div_le_iff₀ (mul_pos hr hsqrtξ)).mp hbig
    rw [Real.rpow_two] at hh
    nlinarith only [hh]
  intro R hR H qA hH C0 hC β δ Q0 Q1 d0 d1 hqA ml mlen hmlen J hJ U aw V surv
  let P := Nat.primesLE ⌊w⌋₊
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp h).2
  have hn : 2 ≤ ⌊w⌋₊ := (Nat.le_floor_iff hw0.le).mpr (by exact_mod_cast hw)
  have hM : (H : ℝ) ≤ mlen := by
    change (H : ℝ) ≤ (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
    exact le_add_of_nonneg_right (by positivity)
  have hJ0 : 0 < J := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hw0 a).trans_le hJ)
  have haw : 0 ≤ aw := by
    unfold aw
    have : 0 ≤ mlen := (Nat.cast_nonneg H).trans hM
    positivity
  have hd : 1 ≤ r * ((J : ℝ) * density P) := by
    have hh : w ^ (a - b) ≤ (J : ℝ) * density P := by
      rw [sub_eq_add_neg, Real.rpow_add hw0]
      exact mul_le_mul hJ hV (Real.rpow_nonneg hw0.le _) (Nat.cast_nonneg _)
    have h := (div_le_iff₀ hr).mp (hJdiag.trans hh)
    linarith
  let D := ⌊w⌋₊ ^ K
  let er : ℝ := (4 : ℝ)^16 * ((D : ℝ) + 1) * D / Real.sqrt mlen
  have her : er ≤ r * density P ^ 2 := by
    have h := error_at_length K w ξ r mlen hw hξ hr hbig' hmlen
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply pow_le_pow_left₀ (inv_nonneg.mpr hw0.le) _ 2
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hw1
      (neg_le_neg (min_le_right (a / 2) (1 : ℝ)))).trans hV
  have hV1 : density P ≤ 1 := pairProduct_diag P 0 ▸ pairProduct_le_one P hp 0 0
  have hV0 : 0 ≤ density P := (density_pos P hp).le
  have hmass : (U.card : ℝ) * aw ≤ 1 + r := by
    have hh := model_mass ⌊w⌋₊ m H hn hH ml mlen hM
    change |(U.card : ℝ) * aw - 1| ≤ er at hh
    have hs : density P ^ 2 ≤ 1 := by nlinarith
    have h := (abs_le.mp hh).2.trans (her.trans (mul_le_of_le_one_right hr.le hs))
    linarith
  have hpair (i j : ℕ) :
      |(((U.filter fun x => surv i x ∧ surv j x).card : ℝ) * aw) -
        pairProduct P i j| ≤ r * pairProduct P i j + r * density P ^ 2 := by
    have hh := joint_pair ⌊w⌋₊ m H qA hn hm0 hH C0 hC β δ ml mlen hM hqA i j
    have hh' := hh.trans (add_le_add
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hme (pairProduct_nonneg P hp i j)) her)
    convert hh' using 4
  have hout := small_chebyshev U surv P hp J hJ0 aw r η τ haw hr.le hr1 hη hrτ hd hmass
  have hout' := hout (by
    intro i j
    convert hpair i j using 4
    apply congrArg (fun S : Finset (ℤ × ℕ × ℕ) => (S.card : ℝ))
    ext v
    simp only [mem_filter])
  convert hout' using 1
  apply congrArg (fun S : Finset (ℤ × ℕ × ℕ) => (S.card : ℝ) * aw)
  ext v
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  dsimp only [V, density, P]
  apply Iff.of_eq
  congr 6


end
end OMA.SmallResidueModel

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.SmallResidueModel.prove_h2
