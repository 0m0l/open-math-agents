import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
import Mathlib

-- Credit: @longvvy
/-!
# Proof of `Erdos101.erdos_101.R1.H1.R4.H2.R2.H1.R1.H1`

Partition the sorted distinct second coordinates of `S` into `K` consecutive intervals
of size at most `|S| / K + 1`. By the four-point-per-height hypothesis, each induced
horizontal strip `B m` has cardinality at most `4 * (|S| / K + 1)`. Any hyperedge `e a`
hitting some strip twice determines a unique ordered pair in `(B m).offDiag` by linearity,
eliminating at most `64 / K * |S|^2 ≤ (δ / 2) * |S|^2` hyperedges. Each remaining edge
hits four distinct strips (with a witness in `W` in one strip), so pigeonholing the
ordered 4-tuple of strip indices in `Fin 4 → Fin K` yields `C ⊆ A` with `P 0 ⊆ W` and
pairwise height-separated parts `P : Fin 4 → Finset ℝ²`.
-/

namespace Erdos101R1H1R4H1Proof

open EuclideanGeometry
open scoped Classical BigOperators

private lemma div_block_card_le {n K c : ℕ} (hK : 0 < K) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card ≤ n / K + 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  let s := ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).image Fin.val
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card = s.card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm_mem : m ∈ s := Finset.min'_mem s hs
    obtain ⟨i₀, hi₀, hi₀_val⟩ := Finset.mem_image.mp hm_mem
    have hi₀_eq : i₀.val * K / n = c := (Finset.mem_filter.mp hi₀).2
    have hsub : s ⊆ Finset.Ico m (m + (n / K + 1)) := by
      intro x hx
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le s x hx, ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj_eq : j.val * K / n = c := (Finset.mem_filter.mp hj).2
      have hdiv_le : m * K / n = c := by rw [← hi₀_val]; exact hi₀_eq
      have hm_lt : c * n ≤ m * K := by
        rw [← hdiv_le]
        exact Nat.div_mul_le_self (m * K) n
      have hj_lt : j.val * K < (c + 1) * n := by
        have : j.val * K / n < c + 1 := by omega
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mp this
      have hj_lt' : j.val * K < c * n + n := by
        simpa [Nat.add_one_mul] using hj_lt
      have hdiff : (j.val - m) * K < n := by
        rw [Nat.sub_mul]
        omega
      have hle_div : j.val - m ≤ n / K := by
        by_contra! hgt
        have h1 : (n / K + 1) * K ≤ (j.val - m) * K := Nat.mul_le_mul_right K hgt
        have h2 : n < (n / K + 1) * K := by
          rw [mul_comm]
          exact Nat.lt_mul_div_succ n hK
        omega
      omega
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem erdos_101_r1_h1_r4_h2_r2_h1_r1_h1 :
    OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H1 := by
  classical
  intro δ hδ
  obtain ⟨K, hK_real⟩ := exists_nat_ge (128 / δ)
  let K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hK'_real : 128 / δ ≤ (K' : ℝ) :=
    hK_real.trans (by exact_mod_cast le_max_left K 1)
  refine ⟨δ / (2 * (K' : ℝ) ^ 4), by positivity, K', ?_⟩
  intro S W hKS hWS hcap ι A e hA_dense hedge hlin
  have hS_pos : 0 < S.card := lt_of_lt_of_le hK' hKS
  let H : Finset ℝ := S.image (fun p => p 1)
  let n := H.card
  have hn_le : n ≤ S.card := Finset.card_image_le
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.card_pos.mp hS_pos).choose_spec⟩
  let iso : Fin n ≃o H := H.orderIsoOfFin rfl
  let I : Fin K' → Finset ℝ := fun m =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K' / n = m.val)).image (fun i => (iso i).1)
  let B : Fin K' → Finset ℝ² := fun m => S.filter (fun p => p 1 ∈ I m)
  have hI_card : ∀ m : Fin K', (I m).card ≤ n / K' + 1 := fun m =>
    Finset.card_image_le.trans (div_block_card_le hK')
  have hB_sub : ∀ m : Fin K', B m ⊆ S := fun _ => Finset.filter_subset _ _
  have hB_card_nat : ∀ m : Fin K', (B m).card ≤ 4 * (S.card / K' + 1) := by
    intro m
    have hcov : B m ⊆ (I m).biUnion (fun t => S.filter (fun p => p 1 = t)) := by
      intro p hp
      obtain ⟨hpS, hpI⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨p 1, hpI, Finset.mem_filter.mpr ⟨hpS, rfl⟩⟩
    calc (B m).card ≤ ((I m).biUnion (fun t => S.filter (fun p => p 1 = t))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ t ∈ I m, (S.filter (fun p => p 1 = t)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ I m, 4 := Finset.sum_le_sum (fun t _ => hcap t)
      _ = (I m).card * 4 := by simp
      _ ≤ (n / K' + 1) * 4 := Nat.mul_le_mul_right 4 (hI_card m)
      _ ≤ (S.card / K' + 1) * 4 := Nat.mul_le_mul_right 4 (Nat.add_le_add_right (Nat.div_le_div_right hn_le) 1)
      _ = 4 * (S.card / K' + 1) := Nat.mul_comm _ _
  have hB_card_real : ∀ m : Fin K', ((B m).card : ℝ) ≤ 8 * (S.card : ℝ) / (K' : ℝ) := by
    intro m
    have hKposR : (0 : ℝ) < K' := by exact_mod_cast hK'
    have h1 : ((B m).card : ℝ) ≤ 4 * ((S.card / K' : ℕ) + 1 : ℝ) := by
      exact_mod_cast hB_card_nat m
    have hdiv : ((S.card / K' : ℕ) : ℝ) ≤ (S.card : ℝ) / K' := by
      rw [le_div_iff₀ hKposR]
      exact_mod_cast Nat.div_mul_le_self S.card K'
    have hK_le_S : (1 : ℝ) ≤ (S.card : ℝ) / K' := by
      rw [le_div_iff₀ hKposR, one_mul]
      exact_mod_cast hKS
    calc ((B m).card : ℝ) ≤ 4 * ((S.card / K' : ℕ) + 1 : ℝ) := h1
      _ ≤ 4 * ((S.card : ℝ) / K' + (S.card : ℝ) / K') := by linarith
      _ = 8 * (S.card : ℝ) / (K' : ℝ) := by ring
  have hB_sep : ∀ m₁ m₂ : Fin K', m₁ < m₂ → ∀ x ∈ B m₁, ∀ y ∈ B m₂, x 1 < y 1 := by
    intro m₁ m₂ hm x hx y hy
    obtain ⟨_, hxI⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyI⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxI
    obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hyI
    have hi_eq : i.val * K' / n = m₁.val := (Finset.mem_filter.mp hi).2
    have hj_eq : j.val * K' / n = m₂.val := (Finset.mem_filter.mp hj).2
    have hij : i < j := by
      by_contra! hji
      have hdiv : j.val * K' / n ≤ i.val * K' / n :=
        Nat.div_le_div_right (Nat.mul_le_mul_right K' hji)
      have hm_lt : m₁.val < m₂.val := hm
      omega
    rw [← hix, ← hjy]
    exact iso.strictMono hij
  let blockOf : ℝ² → Fin K' := fun p =>
    if hp : p 1 ∈ H then
      ⟨(iso.symm ⟨p 1, hp⟩).val * K' / n,
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (iso.symm ⟨p 1, hp⟩).isLt hK')⟩
    else ⟨0, hK'⟩
  have hblockOf_mem : ∀ p ∈ S, p ∈ B (blockOf p) := by
    intro p hp
    have hpH : p 1 ∈ H := Finset.mem_image_of_mem _ hp
    refine Finset.mem_filter.mpr ⟨hp, Finset.mem_image.mpr ⟨iso.symm ⟨p 1, hpH⟩, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [blockOf, dif_pos hpH]
    · exact congrArg Subtype.val (iso.apply_symm_apply ⟨p 1, hpH⟩)
  let Abad := A.filter (fun a => ∃ m : Fin K', 2 ≤ (e a ∩ B m).card)
  let Agood := A.filter (fun a => ∀ m : Fin K', (e a ∩ B m).card ≤ 1)
  have hAsplit : Agood.card + Abad.card = A.card := by
    have heq : Abad = A.filter (fun a => ¬ ∀ m : Fin K', (e a ∩ B m).card ≤ 1) := by
      ext a
      simp only [Abad, Finset.mem_filter, not_forall, not_le]
      exact ⟨fun ⟨hA, m, hm⟩ => ⟨hA, m, by omega⟩, fun ⟨hA, m, hm⟩ => ⟨hA, m, by omega⟩⟩
    rw [heq]
    exact Finset.card_filter_add_card_filter_not _
  have hAbad_pairs : ∀ a ∈ Abad, ∃ pq ∈ Finset.univ.biUnion (fun m : Fin K' => (B m).offDiag),
      pq.1 ≠ pq.2 ∧ pq.1 ∈ e a ∧ pq.2 ∈ e a := by
    intro a ha
    obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp ha
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (e a ∩ B m).card)
    obtain ⟨hpe, hpB⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqe, hqB⟩ := Finset.mem_inter.mp hq
    exact ⟨(p, q), Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_offDiag.mpr ⟨hpB, hqB, hpq⟩⟩,
      hpq, hpe, hqe⟩
  choose! badPair hbadPair_mem hbadPair_ne hbadPair_1 hbadPair_2 using hAbad_pairs
  have hAbad_le_nat : Abad.card ≤ ∑ m : Fin K', (B m).card ^ 2 := by
    have hinj : Set.InjOn badPair (Abad : Set ι) := by
      intro a ha b hb heq
      have h1b : (badPair a).1 ∈ e b := heq ▸ hbadPair_1 b hb
      have h2b : (badPair a).2 ∈ e b := heq ▸ hbadPair_2 b hb
      exact hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (badPair a).1 (hbadPair_1 a ha) (badPair a).2 (hbadPair_2 a ha)
        (hbadPair_ne a ha) h1b h2b
    have hcard_le := Finset.card_le_card_of_injOn badPair (fun a ha => hbadPair_mem a ha) hinj
    refine hcard_le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_))
    rw [sq, ← Finset.card_product]
    exact Finset.card_le_card (fun xy hxy =>
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hxy).1, (Finset.mem_offDiag.mp hxy).2.1⟩)
  have hAbad_le_real : (Abad.card : ℝ) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
    have hKposR : (0 : ℝ) < K' := by exact_mod_cast hK'
    have hsum : (Abad.card : ℝ) ≤ ∑ _m : Fin K', (8 * (S.card : ℝ) / K') ^ 2 := by
      refine (Nat.cast_le.mpr hAbad_le_nat).trans ?_
      push_cast
      refine Finset.sum_le_sum fun m _ => ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hB_card_real m) 2
    have hsum_eq : (∑ _m : Fin K', (8 * (S.card : ℝ) / K') ^ 2) = 64 / (K' : ℝ) * (S.card : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have h64 : 64 / (K' : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hKposR]
      have h1 := (div_le_iff₀ hδ).mp hK'_real
      linarith
    exact hsum.trans (hsum_eq ▸ mul_le_mul_of_nonneg_right h64 (sq_nonneg _))
  have hAgood_dense : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (Agood.card : ℝ) := by
    have hsplitR : (Agood.card : ℝ) + (Abad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAsplit
    linarith
  have hAgood_pos : 0 < Agood.card := by
    have hposR : (0 : ℝ) < (δ / 2) * (S.card : ℝ) ^ 2 := by positivity
    exact_mod_cast hposR.trans_le hAgood_dense
  have hgood_witness : ∀ a ∈ Agood, ∃ p₀ ∈ W, p₀ ∈ e a :=
    fun a ha => (hedge a (Finset.mem_filter.mp ha).1).2.2
  choose! w0 hw0W hw0e using hgood_witness
  have hsig_ex : ∀ a ∈ Agood, ∃ σ : Fin 4 → Fin K', Function.Injective σ ∧
      σ 0 = blockOf (w0 a) ∧ ∀ i, ∃ p ∈ B (σ i), p ∈ e a := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have haGood : ∀ m : Fin K', (e a ∩ B m).card ≤ 1 := (Finset.mem_filter.mp ha).2
    have hcard3 : ((e a).erase (w0 a)).card = 3 := by
      rw [Finset.card_erase_of_mem (hw0e a ha), (hedge a haA).2.1]
    let eqv := ((e a).erase (w0 a)).equivFinOfCardEq hcard3
    let pt : Fin 4 → ℝ² := fun i => match i with
      | 0 => w0 a
      | ⟨1, _⟩ => (eqv.symm ⟨0, by decide⟩).1
      | ⟨2, _⟩ => (eqv.symm ⟨1, by decide⟩).1
      | ⟨3, _⟩ => (eqv.symm ⟨2, by decide⟩).1
    have hpt_e : ∀ i, pt i ∈ e a := by
      intro i
      fin_cases i
      · exact hw0e a ha
      · exact Finset.erase_subset _ _ (eqv.symm ⟨0, by decide⟩).2
      · exact Finset.erase_subset _ _ (eqv.symm ⟨1, by decide⟩).2
      · exact Finset.erase_subset _ _ (eqv.symm ⟨2, by decide⟩).2
    have hpt_inj : Function.Injective pt := by
      have h0ne : ∀ k : Fin 3, w0 a ≠ (eqv.symm k).1 := fun k he =>
        (Finset.mem_erase.mp (eqv.symm k).2).1 he.symm
      have hkne : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → (eqv.symm k₁).1 ≠ (eqv.symm k₂).1 :=
        fun k₁ k₂ hk he => hk (eqv.symm.injective (Subtype.ext he))
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h0ne 0 hij).elim
      · exact (h0ne 1 hij).elim
      · exact (h0ne 2 hij).elim
      · exact (h0ne 0 hij.symm).elim
      · rfl
      · exact (hkne 0 1 (by decide) hij).elim
      · exact (hkne 0 2 (by decide) hij).elim
      · exact (h0ne 1 hij.symm).elim
      · exact (hkne 1 0 (by decide) hij).elim
      · rfl
      · exact (hkne 1 2 (by decide) hij).elim
      · exact (h0ne 2 hij.symm).elim
      · exact (hkne 2 0 (by decide) hij).elim
      · exact (hkne 2 1 (by decide) hij).elim
      · rfl
    refine ⟨fun i => blockOf (pt i), ?_, rfl, fun i => ?_⟩
    · intro i j hij
      apply hpt_inj
      by_contra hne
      have hpiB : pt i ∈ B (blockOf (pt i)) := hblockOf_mem (pt i) ((hedge a haA).1 (hpt_e i))
      have hpjB : pt j ∈ B (blockOf (pt j)) := hblockOf_mem (pt j) ((hedge a haA).1 (hpt_e j))
      have hij' : blockOf (pt i) = blockOf (pt j) := hij
      rw [hij'] at hpiB
      have htwo : 1 < (e a ∩ B (blockOf (pt j))).card := Finset.one_lt_card.mpr
        ⟨pt i, Finset.mem_inter.mpr ⟨hpt_e i, hpiB⟩, pt j, Finset.mem_inter.mpr ⟨hpt_e j, hpjB⟩, hne⟩
      exact (not_lt_of_ge (haGood (blockOf (pt j)))) htwo
    · exact ⟨pt i, hblockOf_mem (pt i) ((hedge a haA).1 (hpt_e i)), hpt_e i⟩
  let sig : ι → Fin 4 → Fin K' := fun a =>
    if ha : a ∈ Agood then (hsig_ex a ha).choose else fun _ => ⟨0, hK'⟩
  have hsig_inj : ∀ a ∈ Agood, Function.Injective (sig a) := fun a ha => by
    simpa [sig, dif_pos ha] using (hsig_ex a ha).choose_spec.1
  have hsig_0 : ∀ a ∈ Agood, sig a 0 = blockOf (w0 a) := fun a ha => by
    simpa [sig, dif_pos ha] using (hsig_ex a ha).choose_spec.2.1
  have hsig_hit : ∀ a ∈ Agood, ∀ i, ∃ p ∈ B (sig a i), p ∈ e a := fun a ha i => by
    simpa [sig, dif_pos ha] using (hsig_ex a ha).choose_spec.2.2 i
  have hpig : ∃ τ : Fin 4 → Fin K', Function.Injective τ ∧
      Agood.card ≤ K' ^ 4 * (Agood.filter (fun a => sig a = τ)).card ∧
      ∀ a ∈ Agood.filter (fun a => sig a = τ), w0 a ∈ B (τ 0) ∩ W ∧ w0 a ∈ e a := by
    have hsum : (∑ τ : Fin 4 → Fin K', (Agood.filter (fun a => sig a = τ)).card) = Agood.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨sig a, ha, rfl⟩⟩
      · intro τ₁ _ τ₂ _ hne
        apply Finset.disjoint_left.mpr
        intro a ha1 ha2
        exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have hmax : ∃ τ : Fin 4 → Fin K',
        Agood.card ≤ K' ^ 4 * (Agood.filter (fun a => sig a = τ)).card := by
      have : Nonempty (Fin K') := ⟨⟨0, hK'⟩⟩
      by_contra! hlt
      have h1 : K' ^ 4 * (∑ τ : Fin 4 → Fin K', (Agood.filter (fun a => sig a = τ)).card) <
          ∑ _τ : Fin 4 → Fin K', Agood.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun τ _ => hlt τ)
      have hcard_univ : (Finset.univ : Finset (Fin 4 → Fin K')).card = K' ^ 4 := by simp
      rw [Finset.sum_const, hcard_univ, smul_eq_mul, hsum] at h1
      nlinarith
    obtain ⟨τ, hτ⟩ := hmax
    have hne : (Agood.filter (fun a => sig a = τ)).Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hzero
      have hz : (Agood.filter (fun a => sig a = τ)).card = 0 := by omega
      rw [hz, mul_zero] at hτ
      omega
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨ha₀G, ha₀_eq⟩ := Finset.mem_filter.mp ha₀
    refine ⟨τ, ha₀_eq ▸ hsig_inj a₀ ha₀G, hτ, fun a ha => ?_⟩
    obtain ⟨haG, ha_eq⟩ := Finset.mem_filter.mp ha
    have hwB : w0 a ∈ B (τ 0) := by
      rw [← ha_eq, hsig_0 a haG]
      exact hblockOf_mem (w0 a) (hWS (hw0W a haG))
    exact ⟨Finset.mem_inter.mpr ⟨hwB, hw0W a haG⟩, hw0e a haG⟩
  obtain ⟨τ, hτ_inj, hC_card, hw_in⟩ := hpig
  let C := Agood.filter (fun a => sig a = τ)
  let P : Fin 4 → Finset ℝ² := fun i => match i with
    | 0 => B (τ 0) ∩ W
    | 1 => B (τ 1)
    | 2 => B (τ 2)
    | 3 => B (τ 3)
  refine ⟨P, C, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_, ?_⟩
  · have hC_real : (Agood.card : ℝ) ≤ (K' : ℝ) ^ 4 * (C.card : ℝ) := by exact_mod_cast hC_card
    have hKposR : (0 : ℝ) < (K' : ℝ) ^ 4 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K' : ℝ) ^ 4)]
    nlinarith [hAgood_dense, hC_real]
  · intro i
    fin_cases i
    · exact Finset.inter_subset_right.trans hWS
    · exact hB_sub (τ 1)
    · exact hB_sub (τ 2)
    · exact hB_sub (τ 3)
  · exact Finset.inter_subset_right
  · intro i j hij
    have hτne : τ i ≠ τ j := fun h => hij (hτ_inj h)
    have hPsub : ∀ k, P k ⊆ B (τ k) := fun k => by
      fin_cases k
      · exact Finset.inter_subset_left
      · exact Finset.Subset.rfl
      · exact Finset.Subset.rfl
      · exact Finset.Subset.rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hτne) with hlt | hlt
    · left
      intro x hx y hy
      exact hB_sep (τ i) (τ j) hlt x (hPsub i hx) y (hPsub j hy)
    · right
      intro x hx y hy
      exact hB_sep (τ j) (τ i) hlt y (hPsub j hy) x (hPsub i hx)
  · intro a ha i
    obtain ⟨haG, ha_eq⟩ := Finset.mem_filter.mp ha
    fin_cases i
    · exact ⟨w0 a, (hw_in a ha).1, (hw_in a ha).2⟩
    · simpa [P, ← ha_eq] using hsig_hit a haG 1
    · simpa [P, ← ha_eq] using hsig_hit a haG 2
    · simpa [P, ← ha_eq] using hsig_hit a haG 3

end Erdos101R1H1R4H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H1 :=
  Erdos101R1H1R4H1Proof.erdos_101_r1_h1_r4_h2_r2_h1_r1_h1
