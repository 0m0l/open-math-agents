import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H2 states the same proposition as OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1.H2,
-- solved in proofs/Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1.H2.lean (LTS 622253e). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/622253ef1fb6e73cbcc272ef038b648e434b5207/proofs/Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1.H2.lean (via LTS Wiki)

-- Credit: @longvvy
/-!
# Proof of `Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1.H2`

Partition the sorted distinct first coordinates of `S` into `K'` consecutive blocks `B m`
of size at most `|S| / K' + 1 ≤ 2 |S| / K'`. Any edge `e ∈ E` hitting some block twice
determines a unique ordered pair in `(B m).offDiag` by linearity (`|e ∩ f| ≤ 1`), eliminating
at most `4 / K' * |S|^2 ≤ (ρ / 2) * |S|^2` edges. For each remaining edge `e`, picking a
marked witness `w0 e ∈ e ∩ T` and three companions in distinct blocks yields an injective
block signature `Fin 4 → Fin K'`. Pigeonholing over `Fin 4 → Fin K'` produces four
nonempty pairwise-disjoint x-separated blocks `A ⊆ T`, `B, C, D ⊆ S` on which the map
`e ↦ (p0 e, p1 e)` into `(A ×ˢ B).filter ...` is injective by linearity.
-/

namespace Erdos101R1H1R5H2Proof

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

theorem erdos_101_r1_h1_r5_h2_r3_h1_r1_h2 :
    OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H2 := by
  classical
  intro ρ hρ
  obtain ⟨K, hK_real⟩ := exists_nat_ge (8 / ρ)
  let K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hK'_real : 8 / ρ ≤ (K' : ℝ) :=
    hK_real.trans (by exact_mod_cast le_max_left K 1)
  refine ⟨ρ / (2 * (K' : ℝ) ^ 4), by positivity, K', ?_⟩
  intro S T E hKS hTS hS_inj hE_dense hE_edge hE_lin
  have hS_pos : 0 < S.card := lt_of_lt_of_le hK' hKS
  let X : Finset ℝ := S.image (fun p => p 0)
  let n := X.card
  have hn_eq : n = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq he
    exact hS_inj p hp q hq he
  have hn_pos : 0 < n := hn_eq ▸ hS_pos
  let iso : Fin n ≃o X := X.orderIsoOfFin rfl
  let I : Fin K' → Finset ℝ := fun m =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val * K' / n = m.val)).image (fun i => (iso i).1)
  let B : Fin K' → Finset ℝ² := fun m => S.filter (fun p => p 0 ∈ I m)
  have hI_card : ∀ m : Fin K', (I m).card ≤ n / K' + 1 := fun m =>
    Finset.card_image_le.trans (div_block_card_le hK')
  have hB_sub : ∀ m : Fin K', B m ⊆ S := fun _ => Finset.filter_subset _ _
  have hB_card_nat : ∀ m : Fin K', (B m).card ≤ S.card / K' + 1 := by
    intro m
    have hinjB : Set.InjOn (fun p : ℝ² => p 0) (B m : Set ℝ²) := by
      intro p hp q hq he
      exact hS_inj p (hB_sub m hp) q (hB_sub m hq) he
    have himg : (B m).image (fun p => p 0) ⊆ I m := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    calc (B m).card = ((B m).image (fun p => p 0)).card :=
          (Finset.card_image_of_injOn hinjB).symm
      _ ≤ (I m).card := Finset.card_le_card himg
      _ ≤ n / K' + 1 := hI_card m
      _ = S.card / K' + 1 := by rw [hn_eq]
  have hB_card_real : ∀ m : Fin K', ((B m).card : ℝ) ≤ 2 * (S.card : ℝ) / (K' : ℝ) := by
    intro m
    have hKposR : (0 : ℝ) < K' := by exact_mod_cast hK'
    have h1 : ((B m).card : ℝ) ≤ ((S.card / K' : ℕ) + 1 : ℝ) := by
      exact_mod_cast hB_card_nat m
    have hdiv : ((S.card / K' : ℕ) : ℝ) ≤ (S.card : ℝ) / K' := by
      rw [le_div_iff₀ hKposR]
      exact_mod_cast Nat.div_mul_le_self S.card K'
    have hK_le_S : (1 : ℝ) ≤ (S.card : ℝ) / K' := by
      rw [le_div_iff₀ hKposR, one_mul]
      exact_mod_cast hKS
    calc ((B m).card : ℝ) ≤ ((S.card / K' : ℕ) : ℝ) + 1 := h1
      _ ≤ (S.card : ℝ) / K' + (S.card : ℝ) / K' := add_le_add hdiv hK_le_S
      _ = 2 * (S.card : ℝ) / (K' : ℝ) := by ring
  have hB_sep : ∀ m₁ m₂ : Fin K', m₁ < m₂ → ∀ x ∈ B m₁, ∀ y ∈ B m₂, x 0 < y 0 := by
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
  have hB_disj : ∀ m₁ m₂ : Fin K', m₁ ≠ m₂ → Disjoint (B m₁) (B m₂) := by
    intro m₁ m₂ hne
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact (hB_sep m₁ m₂ hlt x hx1 x hx2).ne rfl
    · exact (hB_sep m₂ m₁ hlt x hx2 x hx1).ne rfl
  let blockOf : ℝ² → Fin K' := fun p =>
    if hp : p 0 ∈ X then
      ⟨(iso.symm ⟨p 0, hp⟩).val * K' / n,
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (iso.symm ⟨p 0, hp⟩).isLt hK')⟩
    else ⟨0, hK'⟩
  have hblockOf_mem : ∀ p ∈ S, p ∈ B (blockOf p) := by
    intro p hp
    have hpX : p 0 ∈ X := Finset.mem_image_of_mem _ hp
    refine Finset.mem_filter.mpr ⟨hp, Finset.mem_image.mpr ⟨iso.symm ⟨p 0, hpX⟩, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [blockOf, dif_pos hpX]
    · exact congrArg Subtype.val (iso.apply_symm_apply ⟨p 0, hpX⟩)
  let Ebad := E.filter (fun e => ∃ m : Fin K', 2 ≤ (e ∩ B m).card)
  let Egood := E.filter (fun e => ∀ m : Fin K', (e ∩ B m).card ≤ 1)
  have hEsplit : Egood.card + Ebad.card = E.card := by
    have heq : Ebad = E.filter (fun e => ¬ ∀ m : Fin K', (e ∩ B m).card ≤ 1) := by
      ext e
      simp only [Ebad, Finset.mem_filter, not_forall, not_le]
      exact ⟨fun ⟨hE, m, hm⟩ => ⟨hE, m, by omega⟩, fun ⟨hE, m, hm⟩ => ⟨hE, m, by omega⟩⟩
    rw [heq]
    exact Finset.card_filter_add_card_filter_not _
  have hEbad_pairs : ∀ e ∈ Ebad, ∃ pq ∈ Finset.univ.biUnion (fun m : Fin K' => (B m).offDiag),
      pq.1 ≠ pq.2 ∧ pq.1 ∈ e ∧ pq.2 ∈ e := by
    intro e he
    obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (e ∩ B m).card)
    obtain ⟨hpe, hpB⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqe, hqB⟩ := Finset.mem_inter.mp hq
    exact ⟨(p, q), Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_offDiag.mpr ⟨hpB, hqB, hpq⟩⟩,
      hpq, hpe, hqe⟩
  choose! badPair hbadPair_mem hbadPair_ne hbadPair_1 hbadPair_2 using hEbad_pairs
  have hEbad_le_nat : Ebad.card ≤ ∑ m : Fin K', (B m).card ^ 2 := by
    have hinj : Set.InjOn badPair (Ebad : Set (Finset ℝ²)) := by
      intro e he f hf heq
      by_contra hne
      have h1f : (badPair e).1 ∈ f := heq ▸ hbadPair_1 f hf
      have h2f : (badPair e).2 ∈ f := heq ▸ hbadPair_2 f hf
      have h2 : 2 ≤ (e ∩ f).card := Finset.one_lt_card.mpr
        ⟨(badPair e).1, Finset.mem_inter.mpr ⟨hbadPair_1 e he, h1f⟩,
         (badPair e).2, Finset.mem_inter.mpr ⟨hbadPair_2 e he, h2f⟩, hbadPair_ne e he⟩
      exact (not_lt_of_ge (hE_lin e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne)) h2
    have hcard_le := Finset.card_le_card_of_injOn badPair (fun e he => hbadPair_mem e he) hinj
    refine hcard_le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_))
    rw [sq, ← Finset.card_product]
    exact Finset.card_le_card (fun xy hxy =>
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hxy).1, (Finset.mem_offDiag.mp hxy).2.1⟩)
  have hEbad_le_real : (Ebad.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
    have hKposR : (0 : ℝ) < K' := by exact_mod_cast hK'
    have hsum : (Ebad.card : ℝ) ≤ ∑ _m : Fin K', (2 * (S.card : ℝ) / K') ^ 2 := by
      refine (Nat.cast_le.mpr hEbad_le_nat).trans ?_
      push_cast
      refine Finset.sum_le_sum fun m _ => ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hB_card_real m) 2
    have hsum_eq : (∑ _m : Fin K', (2 * (S.card : ℝ) / K') ^ 2) = 4 / (K' : ℝ) * (S.card : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have h4 : 4 / (K' : ℝ) ≤ ρ / 2 := by
      rw [div_le_iff₀ hKposR]
      have h1 := (div_le_iff₀ hρ).mp hK'_real
      linarith
    exact hsum.trans (hsum_eq ▸ mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
  have hEgood_dense : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Egood.card : ℝ) := by
    have hsplitR : (Egood.card : ℝ) + (Ebad.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEsplit
    linarith
  have hEgood_pos : 0 < Egood.card := by
    have hposR : (0 : ℝ) < (ρ / 2) * (S.card : ℝ) ^ 2 := by positivity
    exact_mod_cast hposR.trans_le hEgood_dense
  have hgood_witness : ∀ e ∈ Egood, ∃ p₀ ∈ T, p₀ ∈ e := by
    intro e he
    obtain ⟨p₀, hp₀⟩ := (hE_edge e (Finset.mem_filter.mp he).1).2.2
    obtain ⟨hp₀e, hp₀T⟩ := Finset.mem_inter.mp hp₀
    exact ⟨p₀, hp₀T, hp₀e⟩
  choose! w0 hw0T hw0e using hgood_witness
  have hsig_ex : ∀ e ∈ Egood, ∃ (pt : Fin 4 → ℝ²),
      Function.Injective pt ∧ pt 0 = w0 e ∧ (∀ i, pt i ∈ e) ∧
      Function.Injective (fun i => blockOf (pt i)) := by
    intro e he
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    have heGood : ∀ m : Fin K', (e ∩ B m).card ≤ 1 := (Finset.mem_filter.mp he).2
    have hcard3 : (e.erase (w0 e)).card = 3 := by
      rw [Finset.card_erase_of_mem (hw0e e he), (hE_edge e heE).2.1]
    let eqv := (e.erase (w0 e)).equivFinOfCardEq hcard3
    let pt : Fin 4 → ℝ² := fun i => match i with
      | 0 => w0 e
      | ⟨1, _⟩ => (eqv.symm ⟨0, by decide⟩).1
      | ⟨2, _⟩ => (eqv.symm ⟨1, by decide⟩).1
      | ⟨3, _⟩ => (eqv.symm ⟨2, by decide⟩).1
    have hpt_e : ∀ i, pt i ∈ e := by
      intro i
      fin_cases i
      · exact hw0e e he
      · exact Finset.erase_subset _ _ (eqv.symm ⟨0, by decide⟩).2
      · exact Finset.erase_subset _ _ (eqv.symm ⟨1, by decide⟩).2
      · exact Finset.erase_subset _ _ (eqv.symm ⟨2, by decide⟩).2
    have hpt_inj : Function.Injective pt := by
      have h0ne : ∀ k : Fin 3, w0 e ≠ (eqv.symm k).1 := fun k heq =>
        (Finset.mem_erase.mp (eqv.symm k).2).1 heq.symm
      have hkne : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → (eqv.symm k₁).1 ≠ (eqv.symm k₂).1 :=
        fun k₁ k₂ hk heq => hk (eqv.symm.injective (Subtype.ext heq))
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
    refine ⟨pt, hpt_inj, rfl, hpt_e, ?_⟩
    intro i j hij
    apply hpt_inj
    by_contra hne
    have hpiB : pt i ∈ B (blockOf (pt i)) := hblockOf_mem (pt i) ((hE_edge e heE).1 (hpt_e i))
    have hpjB : pt j ∈ B (blockOf (pt j)) := hblockOf_mem (pt j) ((hE_edge e heE).1 (hpt_e j))
    have hij' : blockOf (pt i) = blockOf (pt j) := hij
    rw [hij'] at hpiB
    have htwo : 1 < (e ∩ B (blockOf (pt j))).card := Finset.one_lt_card.mpr
      ⟨pt i, Finset.mem_inter.mpr ⟨hpt_e i, hpiB⟩, pt j, Finset.mem_inter.mpr ⟨hpt_e j, hpjB⟩, hne⟩
    exact (not_lt_of_ge (heGood (blockOf (pt j)))) htwo
  let sig : Finset ℝ² → Fin 4 → Fin K' := fun e =>
    if he : e ∈ Egood then fun i => blockOf ((hsig_ex e he).choose i) else fun _ => ⟨0, hK'⟩
  have hpig : ∃ τ : Fin 4 → Fin K', Function.Injective τ ∧
      Egood.card ≤ K' ^ 4 * (Egood.filter (fun e => sig e = τ)).card := by
    have hsum : (∑ τ : Fin 4 → Fin K', (Egood.filter (fun e => sig e = τ)).card) = Egood.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨sig e, he, rfl⟩⟩
      · intro τ₁ _ τ₂ _ hne
        apply Finset.disjoint_left.mpr
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    have hmax : ∃ τ : Fin 4 → Fin K',
        Egood.card ≤ K' ^ 4 * (Egood.filter (fun e => sig e = τ)).card := by
      have : Nonempty (Fin K') := ⟨⟨0, hK'⟩⟩
      by_contra! hlt
      have h1 : K' ^ 4 * (∑ τ : Fin 4 → Fin K', (Egood.filter (fun e => sig e = τ)).card) <
          ∑ _τ : Fin 4 → Fin K', Egood.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun τ _ => hlt τ)
      have hcard_univ : (Finset.univ : Finset (Fin 4 → Fin K')).card = K' ^ 4 := by simp
      rw [Finset.sum_const, hcard_univ, smul_eq_mul, hsum] at h1
      nlinarith
    obtain ⟨τ, hτ⟩ := hmax
    have hne : (Egood.filter (fun e => sig e = τ)).Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hzero
      have hz : (Egood.filter (fun e => sig e = τ)).card = 0 := by omega
      rw [hz, mul_zero] at hτ
      omega
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨he₀G, he₀_eq⟩ := Finset.mem_filter.mp he₀
    have hsig_inj : Function.Injective (sig e₀) := by
      simpa [sig, dif_pos he₀G] using (hsig_ex e₀ he₀G).choose_spec.2.2.2
    exact ⟨τ, he₀_eq ▸ hsig_inj, hτ⟩
  obtain ⟨τ, hτ_inj, hC_card⟩ := hpig
  let C_edges := Egood.filter (fun e => sig e = τ)
  have hC_ne : C_edges.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hz : C_edges.card = 0 := by omega
    change Egood.card ≤ K' ^ 4 * C_edges.card at hC_card
    rw [hz, mul_zero] at hC_card
    omega
  let A_set := B (τ 0) ∩ T
  let B_set := B (τ 1)
  let C_set := B (τ 2)
  let D_set := B (τ 3)
  have hmem_pt : ∀ e ∈ C_edges, ∃ p0 ∈ A_set, ∃ p1 ∈ B_set, ∃ p2 ∈ C_set, ∃ p3 ∈ D_set,
      p0 ∈ e ∧ p1 ∈ e ∧ p2 ∈ e ∧ p3 ∈ e ∧ ({p0, p1, p2, p3} : Finset ℝ²) = e := by
    intro e he
    obtain ⟨heG, he_eq⟩ := Finset.mem_filter.mp he
    have heE : e ∈ E := (Finset.mem_filter.mp heG).1
    let pt := (hsig_ex e heG).choose
    have hpt_inj : Function.Injective pt := (hsig_ex e heG).choose_spec.1
    have hpt_0 : pt 0 = w0 e := (hsig_ex e heG).choose_spec.2.1
    have hpt_e : ∀ i, pt i ∈ e := (hsig_ex e heG).choose_spec.2.2.1
    have hblk : ∀ i, blockOf (pt i) = τ i := fun i => by
      have := congrFun he_eq i
      simpa [sig, dif_pos heG] using this
    have hBmem : ∀ i, pt i ∈ B (τ i) := fun i => by
      rw [← hblk i]
      exact hblockOf_mem (pt i) ((hE_edge e heE).1 (hpt_e i))
    have hp0A : pt 0 ∈ A_set := Finset.mem_inter.mpr ⟨hBmem 0, hpt_0 ▸ hw0T e heG⟩
    have hset_eq : ({pt 0, pt 1, pt 2, pt 3} : Finset ℝ²) = e := by
      have hsub : ({pt 0, pt 1, pt 2, pt 3} : Finset ℝ²) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hpt_e _
      have hcard4 : ({pt 0, pt 1, pt 2, pt 3} : Finset ℝ²).card = 4 := by
        have h_eq_img : ({pt 0, pt 1, pt 2, pt 3} : Finset ℝ²) = Finset.univ.image pt := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i <;> simp
        rw [h_eq_img, Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard4, (hE_edge e heE).2.1])
    exact ⟨pt 0, hp0A, pt 1, hBmem 1, pt 2, hBmem 2, pt 3, hBmem 3,
      hpt_e 0, hpt_e 1, hpt_e 2, hpt_e 3, hset_eq⟩
  obtain ⟨e_rep, he_rep⟩ := hC_ne
  obtain ⟨p0r, hp0r, p1r, hp1r, p2r, hp2r, p3r, hp3r, _⟩ := hmem_pt e_rep he_rep
  have hA_ne : A_set.Nonempty := ⟨p0r, hp0r⟩
  have hB_ne : B_set.Nonempty := ⟨p1r, hp1r⟩
  have hC_ne' : C_set.Nonempty := ⟨p2r, hp2r⟩
  have hD_ne : D_set.Nonempty := ⟨p3r, hp3r⟩
  have hA_subB : A_set ⊆ B (τ 0) := Finset.inter_subset_left
  have hAB_disj : Disjoint A_set B_set := (hB_disj (τ 0) (τ 1) (fun h => by exact absurd (hτ_inj h) (by decide))).mono_left hA_subB
  have hAC_disj : Disjoint A_set C_set := (hB_disj (τ 0) (τ 2) (fun h => by exact absurd (hτ_inj h) (by decide))).mono_left hA_subB
  have hAD_disj : Disjoint A_set D_set := (hB_disj (τ 0) (τ 3) (fun h => by exact absurd (hτ_inj h) (by decide))).mono_left hA_subB
  have hBC_disj : Disjoint B_set C_set := hB_disj (τ 1) (τ 2) (fun h => by exact absurd (hτ_inj h) (by decide))
  have hBD_disj : Disjoint B_set D_set := hB_disj (τ 1) (τ 3) (fun h => by exact absurd (hτ_inj h) (by decide))
  have hCD_disj : Disjoint C_set D_set := hB_disj (τ 2) (τ 3) (fun h => by exact absurd (hτ_inj h) (by decide))
  have hne_of_disj : ∀ {X Y : Finset ℝ²}, X.Nonempty → Disjoint X Y → X ≠ Y := by
    intro X Y ⟨x, hx⟩ hdisj heq
    rw [← heq] at hdisj
    exact Finset.disjoint_left.mp hdisj hx hx
  refine ⟨A_set, B_set, C_set, D_set, Finset.inter_subset_right, hB_sub _, hB_sub _, hB_sub _, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_of_disj hA_ne hAB_disj, hne_of_disj hA_ne hAC_disj, hne_of_disj hA_ne hAD_disj⟩,
            ⟨hne_of_disj hB_ne hBC_disj, hne_of_disj hB_ne hBD_disj⟩,
            hne_of_disj hC_ne' hCD_disj⟩
  · have hpair_sep : ∀ (i j : Fin 4) (U V : Finset ℝ²), U ⊆ B (τ i) → V ⊆ B (τ j) → i ≠ j →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0) := by
      intro i j U V hU hV hij
      have hτne : τ i ≠ τ j := fun h => hij (hτ_inj h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hτne) with hlt | hlt
      · exact Or.inl (fun u hu v hv => hB_sep (τ i) (τ j) hlt u (hU hu) v (hV hv))
      · exact Or.inr (fun u hu v hv => hB_sep (τ j) (τ i) hlt v (hV hv) u (hU hu))
    intro U hU V hV hUV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU hV
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl
    · exact (hUV rfl).elim
    · exact hpair_sep 0 1 A_set B_set hA_subB Finset.Subset.rfl (by decide)
    · exact hpair_sep 0 2 A_set C_set hA_subB Finset.Subset.rfl (by decide)
    · exact hpair_sep 0 3 A_set D_set hA_subB Finset.Subset.rfl (by decide)
    · exact hpair_sep 1 0 B_set A_set Finset.Subset.rfl hA_subB (by decide)
    · exact (hUV rfl).elim
    · exact hpair_sep 1 2 B_set C_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact hpair_sep 1 3 B_set D_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact hpair_sep 2 0 C_set A_set Finset.Subset.rfl hA_subB (by decide)
    · exact hpair_sep 2 1 C_set B_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact (hUV rfl).elim
    · exact hpair_sep 2 3 C_set D_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact hpair_sep 3 0 D_set A_set Finset.Subset.rfl hA_subB (by decide)
    · exact hpair_sep 3 1 D_set B_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact hpair_sep 3 2 D_set C_set Finset.Subset.rfl Finset.Subset.rfl (by decide)
    · exact (hUV rfl).elim
  · choose! p0 hp0A p1 hp1B p2 hp2C p3 hp3D hp0e hp1e hp2e hp3e hset_eq using hmem_pt
    let mapPair : Finset ℝ² → ℝ² × ℝ² := fun e => (p0 e, p1 e)
    have hmap_mem : ∀ e ∈ C_edges, mapPair e ∈ (A_set ×ˢ B_set).filter (fun ab => ∃ u ∈ C_set, ∃ v ∈ D_set,
        {ab.1, ab.2, u, v} ∈ E) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0A e he, hp1B e he⟩,
        p2 e, hp2C e he, p3 e, hp3D e he, ?_⟩
      rw [hset_eq e he]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hmap_inj : Set.InjOn mapPair (C_edges : Set (Finset ℝ²)) := by
      intro e he f hf heq
      by_contra hne
      have hp0_eq : p0 e = p0 f := congrArg Prod.fst heq
      have hp1_eq : p1 e = p1 f := congrArg Prod.snd heq
      have hp01_ne : p0 e ≠ p1 e := fun h =>
        Finset.disjoint_left.mp hAB_disj (hp0A e he) (h ▸ hp1B e he)
      have htwo : 2 ≤ (e ∩ f).card := Finset.one_lt_card.mpr
        ⟨p0 e, Finset.mem_inter.mpr ⟨hp0e e he, hp0_eq ▸ hp0e f hf⟩,
         p1 e, Finset.mem_inter.mpr ⟨hp1e e he, hp1_eq ▸ hp1e f hf⟩, hp01_ne⟩
      have heE : e ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hfE : f ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
      exact (not_lt_of_ge (hE_lin e heE f hfE hne)) htwo
    have hcard_le : C_edges.card ≤ ((A_set ×ˢ B_set).filter (fun ab => ∃ u ∈ C_set, ∃ v ∈ D_set,
        {ab.1, ab.2, u, v} ∈ E)).card :=
      Finset.card_le_card_of_injOn mapPair hmap_mem hmap_inj
    have hC_real : (Egood.card : ℝ) ≤ (K' : ℝ) ^ 4 * (C_edges.card : ℝ) := by exact_mod_cast hC_card
    have hle_real : (C_edges.card : ℝ) ≤ ((A_set ×ˢ B_set).filter (fun ab => ∃ u ∈ C_set, ∃ v ∈ D_set,
        {ab.1, ab.2, u, v} ∈ E)).card := by exact_mod_cast hcard_le
    have hcomb : (Egood.card : ℝ) ≤ (K' : ℝ) ^ 4 * (((A_set ×ˢ B_set).filter (fun ab => ∃ u ∈ C_set, ∃ v ∈ D_set,
        {ab.1, ab.2, u, v} ∈ E)).card : ℝ) :=
      hC_real.trans (mul_le_mul_of_nonneg_left hle_real (by positivity))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K' : ℝ) ^ 4)]
    nlinarith [hEgood_dense, hcomb]

end Erdos101R1H1R5H2Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H2 :=
  Erdos101R1H1R5H2Proof.erdos_101_r1_h1_r5_h2_r3_h1_r1_h2
