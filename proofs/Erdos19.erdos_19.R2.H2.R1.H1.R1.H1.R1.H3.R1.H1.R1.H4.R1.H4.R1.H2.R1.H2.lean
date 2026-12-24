import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.lean (LTS a8b7bc0). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8b7bc0996e73cff2c018061322a2958cb9fc378/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.lean (via LTS Wiki)

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2`

Any linear space on `Fin 13` with `55 <= |L|`, `7 <= |L3| <= 11`, `max|b| <= 5`,
full 13-point support, and seven pairwise intersecting large lines (`F subseteq L3`)
admits a proper 13-coloring.

Outline:
1. Fano structure: `F` must be a Fano plane on `A` (`|A| = 7`, all pairs of `A`
   covered by `F`), with `B = Fin 13 \ A` (`|B| = 6`), at most one Fano line of
   size 4, and `<= 4` extra blocks (at most 3 if a Fano line has size 4).
2. Proper 7-coloring `c3 : L3 -> Fin 7` with `>= 3` pure colors disjoint from `B`
   and at most one block intersecting `B` per color.
3. `Fin 6` local-optimum matching lemma + `E19Fournier.fournier_edge_coloring` (`C = 3`)
   colors `G_2[B]` using colors `0..6` avoiding `S_0..S_6`.
4. Pigeonhole extension places one `A-B` edge in colors `0..6` for every `b in B`
   of degree 7 into `A`.
5. Konig bipartite 6-edge-coloring (by Kempe alternating swap) colors the remaining
   bipartite graph `G_2[A, B] \ M_AB` with colors `7..12`.
-/

namespace E19N13H4H2H2

open Finset
open scoped Classical

/- ## Section 1: Pair-budget cost bound and Fano structure -/

lemma cost_bound
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card * (a.card - 1) - 2) ≤ 46 := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => b.card = 2)
  have hdeg_sum : ∑ v : Fin 13,
      ((L2.filter fun e => v ∈ e).card +
       ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1)) = 156 := by
    have hpt : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card +
        ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 := fun v =>
      E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
    simp [hpt]
  rw [Finset.sum_add_distrib] at hdeg_sum
  have hsum2 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card = 2 * L2.card := by
    have h1 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card =
        ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L2, (∑ v : Fin 13, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hfe : (Finset.univ.filter fun v : Fin 13 => v ∈ e) = e := by ext v; simp
      rw [hfe]; exact (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum3 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h1 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
        ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then a.card - 1 else 0 :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  rw [hsum2, hsum3] at hdeg_sum
  have hpart : L2.card + L3.card = L.card := by
    have hdisj : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : L2 ∪ L3 = L := by
      ext a; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; have := hsize a ha
        by_cases hc : a.card = 2
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inr ⟨ha, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hsum_add : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) + 2 * L3.card =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h2 : 2 * L3.card = ∑ _a ∈ L3, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have hge : 2 ≤ a.card * (a.card - 1) := by
      have h1 : 2 ≤ a.card - 1 := by omega
      nlinarith
    omega
  omega

private lemma cost_ge_of_card_ge3 {m : ℕ} (h : 3 ≤ m) : 4 ≤ m * (m - 1) - 2 := by
  have h1 : 2 ≤ m - 1 := by omega
  have h2 : 6 ≤ m * (m - 1) := by nlinarith
  omega

private lemma cost_ge_of_card_ge4 {m : ℕ} (h : 4 ≤ m) : 10 ≤ m * (m - 1) - 2 := by
  have h1 : 3 ≤ m - 1 := by omega
  have h2 : 12 ≤ m * (m - 1) := by nlinarith
  omega

private lemma cost_ge_of_card_ge5 {m : ℕ} (h : 5 ≤ m) : 18 ≤ m * (m - 1) - 2 := by
  have h1 : 4 ≤ m - 1 := by omega
  have h2 : 20 ≤ m * (m - 1) := by nlinarith
  omega

lemma fano_structure
    {L3 F : Finset (Finset (Fin 13))}
    (hFL3 : F ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hle5 : ∀ a ∈ L3, a.card ≤ 5)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hsupp : (L3.biUnion id).card = 13)
    (hF7 : F.card = 7)
    (hFcl : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    ∃ A : Finset (Fin 13),
      A.card = 7 ∧
      (∀ B ∈ F, (B ∩ A).card = 3) ∧
      (∀ v ∈ A, (F.filter fun B => v ∈ B).card = 3) ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∃ B ∈ F, u ∈ B ∧ v ∈ B) ∧
      (∀ E ∈ L3 \ F, (E ∩ A).card ≤ 1) ∧
      ((F.filter fun B => 4 ≤ B.card).card ≤ 1) ∧
      (∀ B ∈ F, B.card ≤ 4) ∧
      ((F.filter fun B => 4 ≤ B.card).card = 1 → (L3 \ F).card ≤ 3) ∧
      (L3 \ F).card ≤ 4 := by
  let dF : Fin 13 → ℕ := fun v => (F.filter fun B => v ∈ B).card
  have hdF_le_card : ∀ v : Fin 13, ∀ B ∈ F, v ∉ B → dF v ≤ B.card := by
    intro v B hBF hvB
    let Sv := F.filter fun X => v ∈ X
    let φ : Sv → Fin 13 := fun X =>
      (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose
    have hφB : ∀ X : Sv, φ X ∈ B := fun X =>
      (Finset.mem_inter.mp (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose_spec).2
    have hφX : ∀ X : Sv, φ X ∈ X.1 := fun X =>
      (Finset.mem_inter.mp (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose_spec).1
    have hφ_inj : Function.Injective φ := by
      intro X1 X2 heq; by_contra hne
      have hxv : φ X1 ≠ v := fun h => hvB (h ▸ hφB X1)
      have hsub : ({v, φ X1} : Finset (Fin 13)) ⊆ X1.1 ∩ X2.1 :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp X1.2).2, (Finset.mem_filter.mp X2.2).2⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hφX X1, heq ▸ hφX X2⟩)⟩
      have h2 : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair hxv.symm).symm ▸ Finset.card_le_card hsub
      have := hlin X1.1 (hFL3 (Finset.mem_filter.mp X1.2).1) X2.1 (hFL3 (Finset.mem_filter.mp X2.2).1)
        (fun h => hne (Subtype.ext h)); omega
    calc dF v = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
      _ ≤ B.card := Finset.card_le_card fun x hx => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hx; exact hφB X
  have hdF_le6 : ∀ v : Fin 13, dF v ≤ 6 := by
    intro v
    let Sv := F.filter fun X => v ∈ X
    have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun X => X.erase v) := by
      intro X1 h1 X2 h2 hne
      change Disjoint (X1.erase v) (X2.erase v)
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hsub : ({v, u} : Finset (Fin 13)) ⊆ X1 ∩ X2 :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu1).2, (Finset.mem_erase.mp hu2).2⟩)⟩
      have h2c : 2 ≤ (X1 ∩ X2).card := (Finset.card_pair (Finset.mem_erase.mp hu1).1.symm).symm ▸ Finset.card_le_card hsub
      have := hlin X1 (hFL3 (Finset.mem_filter.mp h1).1) X2 (hFL3 (Finset.mem_filter.mp h2).1) hne; omega
    have hle12 : (Sv.biUnion fun X => X.erase v).card ≤ 12 := by
      have hsub : Sv.biUnion (fun X => X.erase v) ⊆ Finset.univ.erase v := by
        intro u hu; obtain ⟨X, _, huX⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huX).1, Finset.mem_univ u⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
    rw [Finset.card_biUnion hpw] at hle12
    have h2 : 2 * Sv.card ≤ ∑ X ∈ Sv, (X.erase v).card := by
      calc 2 * Sv.card = ∑ _X ∈ Sv, 2 := by simp [mul_comm]
        _ ≤ ∑ X ∈ Sv, (X.erase v).card := Finset.sum_le_sum fun X hX => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hX).2]
            have := hL3 X (hFL3 (Finset.mem_filter.mp hX).1); omega
    have hSv_eq : Sv.card = dF v := rfl
    omega
  have hdF_le3 : ∀ v : Fin 13, dF v ≤ 3 := by
    intro v; by_contra hgt
    have h4 : 4 ≤ dF v := by omega
    have h6 := hdF_le6 v
    let Sv := F.filter fun X => v ∈ X
    have hSv_eq : Sv.card = dF v := rfl
    let Ov := F \ Sv
    have hOv_card : Ov.card = 7 - dF v := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ F), hF7]
    have hOv_ge : ∀ B ∈ Ov, dF v ≤ B.card := fun B hB =>
      hdF_le_card v B (Finset.mem_sdiff.mp hB).1 (fun hv => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, hv⟩))
    by_cases h6eq : dF v = 6
    · obtain ⟨B, hBO⟩ := Finset.card_pos.mp (by omega : 0 < Ov.card)
      have := hOv_ge B hBO; have := hle5 B (hFL3 (Finset.mem_sdiff.mp hBO).1); omega
    · have hcostF : ∑ a ∈ F, (a.card * (a.card - 1) - 2) ≤ 46 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hFL3 (fun _ _ _ => Nat.zero_le _)).trans hcost
      have hsplit : ∑ a ∈ Sv, (a.card * (a.card - 1) - 2) + ∑ a ∈ Ov, (a.card * (a.card - 1) - 2) =
          ∑ a ∈ F, (a.card * (a.card - 1) - 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ F)]
      have hSv_cost : 4 * dF v ≤ ∑ a ∈ Sv, (a.card * (a.card - 1) - 2) := by
        calc 4 * dF v = ∑ _a ∈ Sv, 4 := by simp [mul_comm, hSv_eq]
          _ ≤ ∑ a ∈ Sv, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha =>
              cost_ge_of_card_ge3 (hL3 a (hFL3 (Finset.mem_filter.mp ha).1))
      by_cases h5eq : dF v = 5
      · have hOv_cost : 18 * Ov.card ≤ ∑ a ∈ Ov, (a.card * (a.card - 1) - 2) := by
          calc 18 * Ov.card = ∑ _a ∈ Ov, 18 := by simp [mul_comm]
            _ ≤ ∑ a ∈ Ov, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha =>
                cost_ge_of_card_ge5 (by have := hOv_ge a ha; omega)
        omega
      · have h4eq : dF v = 4 := by omega
        have hOv_cost : 10 * Ov.card ≤ ∑ a ∈ Ov, (a.card * (a.card - 1) - 2) := by
          calc 10 * Ov.card = ∑ _a ∈ Ov, 10 := by simp [mul_comm]
            _ ≤ ∑ a ∈ Ov, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha =>
                cost_ge_of_card_ge4 (by have := hOv_ge a ha; omega)
        have hL3eqF : L3 = F := by
          by_contra hne
          obtain ⟨E, hEF⟩ := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hFL3))
          have hE4 : 4 ≤ E.card * (E.card - 1) - 2 := cost_ge_of_card_ge3 (hL3 E (Finset.mem_sdiff.mp hEF).1)
          have htot : ∑ a ∈ F, (a.card * (a.card - 1) - 2) + ∑ a ∈ L3 \ F, (a.card * (a.card - 1) - 2) =
              ∑ a ∈ L3, (a.card * (a.card - 1) - 2) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFL3]
          have hgeE : E.card * (E.card - 1) - 2 ≤ ∑ a ∈ L3 \ F, (a.card * (a.card - 1) - 2) :=
            Finset.single_le_sum (f := fun a : Finset (Fin 13) => a.card * (a.card - 1) - 2) (fun _ _ => Nat.zero_le _) hEF
          omega
        have hSv3 : ∀ B ∈ Sv, B.card = 3 := by
          intro B hB; by_contra hne3
          have hB4 : 4 ≤ B.card := by have := hL3 B (hFL3 (Finset.mem_filter.mp hB).1); omega
          have hsp := Finset.add_sum_erase Sv (fun a => a.card * (a.card - 1) - 2) hB
          have her : 4 * (Sv.erase B).card ≤ ∑ a ∈ Sv.erase B, (a.card * (a.card - 1) - 2) := by
            calc 4 * (Sv.erase B).card = ∑ _a ∈ Sv.erase B, 4 := by simp [mul_comm]
              _ ≤ ∑ a ∈ Sv.erase B, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha =>
                  cost_ge_of_card_ge3 (hL3 a (hFL3 (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1))
          rw [Finset.card_erase_of_mem hB] at her
          have h10 : 10 ≤ B.card * (B.card - 1) - 2 := cost_ge_of_card_ge4 hB4
          omega
        have hOv4 : ∀ B ∈ Ov, B.card = 4 := by
          intro B hB; by_contra hne4
          have hB5 : 5 ≤ B.card := by have := hOv_ge B hB; omega
          have hsp := Finset.add_sum_erase Ov (fun a => a.card * (a.card - 1) - 2) hB
          have her : 10 * (Ov.erase B).card ≤ ∑ a ∈ Ov.erase B, (a.card * (a.card - 1) - 2) := by
            calc 10 * (Ov.erase B).card = ∑ _a ∈ Ov.erase B, 10 := by simp [mul_comm]
              _ ≤ ∑ a ∈ Ov.erase B, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha =>
                  cost_ge_of_card_ge4 (by have := hOv_ge a (Finset.mem_erase.mp ha).2; omega)
          rw [Finset.card_erase_of_mem hB] at her
          have h18 : 18 ≤ B.card * (B.card - 1) - 2 := cost_ge_of_card_ge5 hB5
          omega
        have hOv_sub : ∀ B ∈ Ov, B ⊆ Sv.biUnion id := by
          intro B hBO
          have hBF := (Finset.mem_sdiff.mp hBO).1
          have hvB : v ∉ B := fun hv => (Finset.mem_sdiff.mp hBO).2 (Finset.mem_filter.mpr ⟨hBF, hv⟩)
          let φ : Sv → Fin 13 := fun X =>
            (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose
          have hφB : ∀ X : Sv, φ X ∈ B := fun X =>
            (Finset.mem_inter.mp (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose_spec).2
          have hφX : ∀ X : Sv, φ X ∈ X.1 := fun X =>
            (Finset.mem_inter.mp (hFcl X.1 (Finset.mem_filter.mp X.2).1 B hBF (fun h => hvB (h ▸ (Finset.mem_filter.mp X.2).2))).choose_spec).1
          have hφ_inj : Function.Injective φ := by
            intro X1 X2 heq; by_contra hne
            have hxv : φ X1 ≠ v := fun h => hvB (h ▸ hφB X1)
            have hsub : ({v, φ X1} : Finset (Fin 13)) ⊆ X1.1 ∩ X2.1 :=
              Finset.insert_subset_iff.mpr
                ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp X1.2).2, (Finset.mem_filter.mp X2.2).2⟩,
                 Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hφX X1, heq ▸ hφX X2⟩)⟩
            have h2 : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair hxv.symm).symm ▸ Finset.card_le_card hsub
            have := hlin X1.1 (hFL3 (Finset.mem_filter.mp X1.2).1) X2.1 (hFL3 (Finset.mem_filter.mp X2.2).1) (fun h => hne (Subtype.ext h)); omega
          have himg_eq : Finset.univ.image φ = B :=
            Finset.eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hx; exact hφB X)
              (by rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe, hOv4 B hBO]; exact le_of_eq h4eq.symm)
          intro x hxB
          rw [← himg_eq] at hxB
          obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hxB
          exact Finset.mem_biUnion.mpr ⟨X.1, X.2, hφX X⟩
        have hU_sub : L3.biUnion id ⊆ insert v (Sv.biUnion fun X => X.erase v) := by
          intro x hx; rw [hL3eqF] at hx
          obtain ⟨B, hBF, hxB⟩ := Finset.mem_biUnion.mp hx
          have hxSv : x ∈ Sv.biUnion id := by
            by_cases hBS : B ∈ Sv
            · exact Finset.mem_biUnion.mpr ⟨B, hBS, hxB⟩
            · exact hOv_sub B (Finset.mem_sdiff.mpr ⟨hBF, hBS⟩) hxB
          obtain ⟨X, hXS, hxX⟩ := Finset.mem_biUnion.mp hxSv
          by_cases hxv : x = v
          · exact Finset.mem_insert.mpr (Or.inl hxv)
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨X, hXS, Finset.mem_erase.mpr ⟨hxv, hxX⟩⟩)
        have hle9 : (L3.biUnion id).card ≤ 9 := by
          calc (L3.biUnion id).card ≤ (insert v (Sv.biUnion fun X => X.erase v)).card := Finset.card_le_card hU_sub
            _ ≤ 1 + (Sv.biUnion fun X => X.erase v).card := by have := Finset.card_insert_le v (Sv.biUnion fun X => X.erase v); omega
            _ ≤ 1 + ∑ X ∈ Sv, (X.erase v).card := by have := Finset.card_biUnion_le (s := Sv) (t := fun X => X.erase v); omega
            _ = 1 + 2 * Sv.card := by
                have : ∑ X ∈ Sv, (X.erase v).card = 2 * Sv.card := by
                  calc ∑ X ∈ Sv, (X.erase v).card = ∑ _X ∈ Sv, 2 := Finset.sum_congr rfl fun X hX => by
                        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hX).2, hSv3 X hX]
                    _ = 2 * Sv.card := by simp [mul_comm]
                rw [this]
            _ = 9 := by omega
        omega
  let A : Finset (Fin 13) := Finset.univ.filter fun v => dF v = 3
  let V2 : Finset (Fin 13) := Finset.univ.filter fun v => dF v = 2
  have hB_sum : ∀ B ∈ F, ∑ v ∈ B, (dF v - 1) = 6 := by
    intro B hBF
    have h1 : ∑ v ∈ B, (dF v - 1) = ∑ v ∈ B, ((F.erase B).filter fun X => v ∈ X).card := by
      refine Finset.sum_congr rfl fun v hvB => ?_
      have heq : (F.erase B).filter (fun X => v ∈ X) = (F.filter fun X => v ∈ X).erase B := by
        ext X; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBF, hvB⟩)]
    rw [h1]
    have h2 : ∑ v ∈ B, ((F.erase B).filter fun X => v ∈ X).card =
        ∑ X ∈ F.erase B, (B ∩ X).card := by
      have ha : ∑ v ∈ B, ((F.erase B).filter fun X => v ∈ X).card =
          ∑ v ∈ B, ∑ X ∈ F.erase B, if v ∈ X then 1 else 0 :=
        Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      rw [ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [h2]
    have h3 : ∑ X ∈ F.erase B, (B ∩ X).card = (F.erase B).card := by
      calc ∑ X ∈ F.erase B, (B ∩ X).card = ∑ _X ∈ F.erase B, 1 := Finset.sum_congr rfl fun X hX => by
            have hXe := Finset.mem_erase.mp hX
            have hge1 : 1 ≤ (B ∩ X).card := Finset.card_pos.mpr (hFcl B hBF X hXe.2 hXe.1.symm)
            have hle1 : (B ∩ X).card ≤ 1 := hlin B (hFL3 hBF) X (hFL3 hXe.2) hXe.1.symm
            omega
        _ = (F.erase B).card := by simp
    rw [h3, Finset.card_erase_of_mem hBF, hF7]
  have hB_ab : ∀ B ∈ F, 2 * (B ∩ A).card + (B ∩ V2).card = 6 := by
    intro B hBF
    have hsum := hB_sum B hBF
    have hrew : ∑ v ∈ B, (dF v - 1) =
        ∑ v ∈ B, ((if v ∈ A then 2 else 0) + (if v ∈ V2 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun v hvB => ?_
      have hge1 : 1 ≤ dF v := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBF, hvB⟩⟩
      have hle3 := hdF_le3 v
      simp only [A, V2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h3 : dF v = 3
      · simp [h3]
      · by_cases h2 : dF v = 2
        · simp [h2]
        · have h1 : dF v = 1 := by omega
          simp [h1]
    rw [hrew, Finset.sum_add_distrib] at hsum
    have hA1 : ∑ v ∈ B, (if v ∈ A then 2 else 0) = 2 * (B ∩ A).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, Finset.filter_mem_eq_inter]
    have hV1 : ∑ v ∈ B, (if v ∈ V2 then 1 else 0) = (B ∩ V2).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    omega
  have hsum_BA : ∑ B ∈ F, (B ∩ A).card = 3 * A.card := by
    have h1 : ∑ B ∈ F, (B ∩ A).card = ∑ B ∈ F, ∑ v ∈ A, if v ∈ B then 1 else 0 :=
      Finset.sum_congr rfl fun B _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    rw [h1, Finset.sum_comm]
    calc ∑ v ∈ A, ∑ B ∈ F, (if v ∈ B then 1 else 0) = ∑ _v ∈ A, 3 := Finset.sum_congr rfl fun v hv => by
          rw [← Finset.card_filter]; exact (Finset.mem_filter.mp hv).2
      _ = 3 * A.card := by simp [mul_comm]
  have hsum_BV2 : ∑ B ∈ F, (B ∩ V2).card = 2 * V2.card := by
    have h1 : ∑ B ∈ F, (B ∩ V2).card = ∑ B ∈ F, ∑ v ∈ V2, if v ∈ B then 1 else 0 :=
      Finset.sum_congr rfl fun B _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    rw [h1, Finset.sum_comm]
    calc ∑ v ∈ V2, ∑ B ∈ F, (if v ∈ B then 1 else 0) = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv => by
          rw [← Finset.card_filter]; exact (Finset.mem_filter.mp hv).2
      _ = 2 * V2.card := by simp [mul_comm]
  have h3A_V2 : 3 * A.card + V2.card = 21 := by
    have hsum6 : ∑ B ∈ F, (2 * (B ∩ A).card + (B ∩ V2).card) = 42 := by
      rw [Finset.sum_congr rfl hB_ab, Finset.sum_const, smul_eq_mul, hF7]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_BA, hsum_BV2] at hsum6; omega
  have hpt_cost : ∀ B ∈ F, 4 + 6 * (3 - (B ∩ A).card) ≤ B.card * (B.card - 1) - 2 := by
    intro B hBF
    have hab := hB_ab B hBF
    have hdisj : Disjoint (B ∩ A) (B ∩ V2) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have c1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have hcard_ge : (B ∩ A).card + (B ∩ V2).card ≤ B.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hba_le3 : (B ∩ A).card ≤ 3 := by omega
    have hle5B := hle5 B (hFL3 hBF)
    have hge3B := hL3 B (hFL3 hBF)
    have hcase : (B ∩ A).card = 3 ∨ (B ∩ A).card = 2 ∨ (B ∩ A).card = 1 ∨ (B ∩ A).card = 0 := by omega
    have hBc : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hcase with h | h | h | h <;> rcases hBc with hB | hB | hB <;>
      (rw [h] at hab hcard_ge ⊢; rw [hB] at hcard_ge ⊢; try omega)
  have hcostF : ∑ B ∈ F, (B.card * (B.card - 1) - 2) ≤ 46 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hFL3 (fun _ _ _ => Nat.zero_le _)).trans hcost
  have hcost_lin : 28 + 6 * (21 - 3 * A.card) ≤ ∑ B ∈ F, (B.card * (B.card - 1) - 2) := by
    have hsum_lin : ∑ B ∈ F, (4 + 6 * (3 - (B ∩ A).card)) = 28 + 6 * (21 - 3 * A.card) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hF7, ← Finset.mul_sum]
      have hsub : ∑ B ∈ F, (3 - (B ∩ A).card) + ∑ B ∈ F, (B ∩ A).card = 21 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ B ∈ F, ((3 - (B ∩ A).card) + (B ∩ A).card) = ∑ _B ∈ F, 3 := Finset.sum_congr rfl fun B hB => by
              have := hB_ab B hB; omega
          _ = 21 := by rw [Finset.sum_const, smul_eq_mul, hF7]
      rw [hsum_BA] at hsub; omega
    rw [← hsum_lin]; exact Finset.sum_le_sum hpt_cost
  have hA7 : A.card = 7 := by
    have hge6 : 6 ≤ A.card := by omega
    have hle7 : A.card ≤ 7 := by omega
    by_contra hne7
    have hA6 : A.card = 6 := by omega
    have hV2_3 : V2.card = 3 := by omega
    have hL3eqF : L3 = F := by
      by_contra hne
      obtain ⟨E, hEF⟩ := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hFL3))
      have hE4 : 4 ≤ E.card * (E.card - 1) - 2 := cost_ge_of_card_ge3 (hL3 E (Finset.mem_sdiff.mp hEF).1)
      have htot : ∑ a ∈ F, (a.card * (a.card - 1) - 2) + ∑ a ∈ L3 \ F, (a.card * (a.card - 1) - 2) =
          ∑ a ∈ L3, (a.card * (a.card - 1) - 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFL3]
      have hgeE : E.card * (E.card - 1) - 2 ≤ ∑ a ∈ L3 \ F, (a.card * (a.card - 1) - 2) :=
        Finset.single_le_sum (f := fun a : Finset (Fin 13) => a.card * (a.card - 1) - 2) (fun _ _ => Nat.zero_le _) hEF
      omega
    have hFsub : ∀ B ∈ F, B ⊆ A ∪ V2 := by
      intro B hBF
      have hdisj : Disjoint (B ∩ A) (B ∩ V2) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have c1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
      have hsubB : (B ∩ A) ∪ (B ∩ V2) ⊆ B := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have heq_cost : 4 + 6 * (3 - (B ∩ A).card) = B.card * (B.card - 1) - 2 := by
        by_contra hlt
        have hgt1 : 4 + 6 * (3 - (B ∩ A).card) + 1 ≤ B.card * (B.card - 1) - 2 := by have := hpt_cost B hBF; omega
        have hsum_gt : ∑ X ∈ F, (4 + 6 * (3 - (X ∩ A).card)) + 1 ≤ ∑ X ∈ F, (X.card * (X.card - 1) - 2) := by
          rw [← Finset.add_sum_erase F (fun X => 4 + 6 * (3 - (X ∩ A).card)) hBF,
              ← Finset.add_sum_erase F (fun X => X.card * (X.card - 1) - 2) hBF]
          have her := Finset.sum_le_sum (s := F.erase B) fun X hX => hpt_cost X (Finset.mem_erase.mp hX).2
          omega
        have hsum_eq : ∑ X ∈ F, (4 + 6 * (3 - (X ∩ A).card)) = 46 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hF7, ← Finset.mul_sum]
          have hsub' : ∑ X ∈ F, (3 - (X ∩ A).card) + ∑ X ∈ F, (X ∩ A).card = 21 := by
            rw [← Finset.sum_add_distrib]
            calc ∑ X ∈ F, ((3 - (X ∩ A).card) + (X ∩ A).card) = ∑ _X ∈ F, 3 := Finset.sum_congr rfl fun X hX => by
                  have := hB_ab X hX; omega
              _ = 21 := by rw [Finset.sum_const, smul_eq_mul, hF7]
          rw [hsum_BA, hA6] at hsub'; omega
        omega
      have hab := hB_ab B hBF
      have hle_c := Finset.card_le_card hsubB
      rw [Finset.card_union_of_disjoint hdisj] at hle_c
      have hcard_eq : (B ∩ A).card + (B ∩ V2).card = B.card := by
        have hba3 : (B ∩ A).card ≤ 3 := by omega
        have hle5B := hle5 B (hFL3 hBF)
        have hcase : (B ∩ A).card = 3 ∨ (B ∩ A).card = 2 ∨ (B ∩ A).card = 1 ∨ (B ∩ A).card = 0 := by omega
        have hBc : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by have := hL3 B (hFL3 hBF); omega
        rcases hcase with h | h | h | h <;> rcases hBc with hB | hB | hB <;>
          (rw [h] at hab hle_c heq_cost ⊢; rw [hB] at hle_c heq_cost ⊢; try omega)
      have heqB : (B ∩ A) ∪ (B ∩ V2) = B :=
        Finset.eq_of_subset_of_card_le hsubB (by rw [Finset.card_union_of_disjoint hdisj, hcard_eq])
      rw [← heqB]
      exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)
    have hU9 : (L3.biUnion id).card ≤ 9 := by
      have hsub : L3.biUnion id ⊆ A ∪ V2 := by
        intro x hx; rw [hL3eqF] at hx; obtain ⟨B, hBF, hxB⟩ := Finset.mem_biUnion.mp hx
        exact hFsub B hBF hxB
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A V2).trans (by omega))
    omega
  have hV2_0 : V2.card = 0 := by omega
  have hBA3 : ∀ B ∈ F, (B ∩ A).card = 3 := by
    intro B hBF
    have hV2e : V2 = ∅ := Finset.card_eq_zero.mp hV2_0
    have := hB_ab B hBF; simp [hV2e] at this; omega
  have hcovA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∃ B ∈ F, u ∈ B ∧ v ∈ B := by
    intro u hu v hv huv
    let Su := F.filter fun B => u ∈ B
    have hSu3 : Su.card = 3 := (Finset.mem_filter.mp hu).2
    have hpw : (Su : Set (Finset (Fin 13))).PairwiseDisjoint (fun B => (B ∩ A).erase u) := by
      intro B1 h1 B2 h2 hne
      change Disjoint ((B1 ∩ A).erase u) ((B2 ∩ A).erase u)
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hsub : ({u, z} : Finset (Fin 13)) ⊆ B1 ∩ B2 :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
             ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hz1).2).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hz2).2).1⟩)⟩
      have h2c : 2 ≤ (B1 ∩ B2).card := (Finset.card_pair (Finset.mem_erase.mp hz1).1.symm).symm ▸ Finset.card_le_card hsub
      have := hlin B1 (hFL3 (Finset.mem_filter.mp h1).1) B2 (hFL3 (Finset.mem_filter.mp h2).1) hne; omega
    have hsubA : Su.biUnion (fun B => (B ∩ A).erase u) ⊆ A.erase u := by
      intro z hz; obtain ⟨B, _, hzB⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzB).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hzB).2).2⟩
    have hcard6 : (Su.biUnion fun B => (B ∩ A).erase u).card = 6 := by
      rw [Finset.card_biUnion hpw]
      calc ∑ B ∈ Su, ((B ∩ A).erase u).card = ∑ _B ∈ Su, 2 := Finset.sum_congr rfl fun B hB => by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB).2, hu⟩),
                hBA3 B (Finset.mem_filter.mp hB).1]
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hSu3]
    have heqA : Su.biUnion (fun B => (B ∩ A).erase u) = A.erase u :=
      Finset.eq_of_subset_of_card_le hsubA (by rw [Finset.card_erase_of_mem hu, hA7, hcard6])
    have hvmem : v ∈ Su.biUnion (fun B => (B ∩ A).erase u) := by
      rw [heqA]; exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨B, hBSu, hvB⟩ := Finset.mem_biUnion.mp hvmem
    exact ⟨B, (Finset.mem_filter.mp hBSu).1, (Finset.mem_filter.mp hBSu).2, (Finset.mem_inter.mp (Finset.mem_erase.mp hvB).2).1⟩
  have hEA1 : ∀ E ∈ L3 \ F, (E ∩ A).card ≤ 1 := by
    intro E hEF; by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (E ∩ A).card)
    obtain ⟨B, hBF, huB, hvB⟩ := hcovA u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
    have hEB : E ≠ B := fun h => (Finset.mem_sdiff.mp hEF).2 (h ▸ hBF)
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ E ∩ B :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, huB⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hvB⟩)⟩
    have h2 : 2 ≤ (E ∩ B).card := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
    have := hlin E (Finset.mem_sdiff.mp hEF).1 B (hFL3 hBF) hEB; omega
  set F4 := F.filter fun B => 4 ≤ B.card
  set Ext := L3 \ F
  have htot_cost : ∑ B ∈ F, (B.card * (B.card - 1) - 2) + ∑ E ∈ Ext, (E.card * (E.card - 1) - 2) ≤ 46 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFL3]; exact hcost
  have hF_cost_ge : 28 + 6 * F4.card ≤ ∑ B ∈ F, (B.card * (B.card - 1) - 2) := by
    set F3 := F.filter fun B => ¬ 4 ≤ B.card
    have hsp := Finset.sum_filter_add_sum_filter_not F (fun B => 4 ≤ B.card) (fun B => B.card * (B.card - 1) - 2)
    have hpc := Finset.card_filter_add_card_filter_not (s := F) (p := fun B => 4 ≤ B.card)
    have h4 : 10 * F4.card ≤ ∑ B ∈ F4, (B.card * (B.card - 1) - 2) := by
      calc 10 * F4.card = ∑ _B ∈ F4, 10 := by simp [mul_comm]
        _ ≤ ∑ B ∈ F4, (B.card * (B.card - 1) - 2) := Finset.sum_le_sum fun B hB =>
            cost_ge_of_card_ge4 (Finset.mem_filter.mp hB).2
    have h3 : 4 * F3.card ≤ ∑ B ∈ F3, (B.card * (B.card - 1) - 2) := by
      calc 4 * F3.card = ∑ _B ∈ F3, 4 := by simp [mul_comm]
        _ ≤ ∑ B ∈ F3, (B.card * (B.card - 1) - 2) := Finset.sum_le_sum fun B hB =>
            cost_ge_of_card_ge3 (hL3 B (hFL3 (Finset.mem_filter.mp hB).1))
    change (∑ B ∈ F4, (B.card * (B.card - 1) - 2)) + (∑ B ∈ F3, (B.card * (B.card - 1) - 2)) = _ at hsp
    change F4.card + F3.card = F.card at hpc
    omega
  have hExt_cost_ge : 4 * Ext.card ≤ ∑ E ∈ Ext, (E.card * (E.card - 1) - 2) := by
    calc 4 * Ext.card = ∑ _E ∈ Ext, 4 := by simp [mul_comm]
      _ ≤ ∑ E ∈ Ext, (E.card * (E.card - 1) - 2) := Finset.sum_le_sum fun E hE =>
          cost_ge_of_card_ge3 (hL3 E (Finset.mem_sdiff.mp hE).1)
  let Bset := Finset.univ \ A
  have hBset6 : Bset.card = 6 := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA7]
  have hcovB_sum : 6 ≤ ∑ B ∈ F, (B \ A).card + ∑ E ∈ Ext, (E \ A).card := by
    have hsub : Bset ⊆ F.biUnion (fun B => B \ A) ∪ Ext.biUnion (fun E => E \ A) := by
      intro v hv
      have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
      have hvU : v ∈ L3.biUnion id := by
        have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
        rw [hUeq]; exact Finset.mem_univ v
      obtain ⟨X, hXL, hvX⟩ := Finset.mem_biUnion.mp hvU
      by_cases hXF : X ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, hXF, Finset.mem_sdiff.mpr ⟨hvX, hvA⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X, Finset.mem_sdiff.mpr ⟨hXL, hXF⟩, Finset.mem_sdiff.mpr ⟨hvX, hvA⟩⟩)
    calc 6 = Bset.card := hBset6.symm
      _ ≤ (F.biUnion (fun B => B \ A) ∪ Ext.biUnion (fun E => E \ A)).card := Finset.card_le_card hsub
      _ ≤ (F.biUnion fun B => B \ A).card + (Ext.biUnion fun E => E \ A).card := Finset.card_union_le _ _
      _ ≤ ∑ B ∈ F, (B \ A).card + ∑ E ∈ Ext, (E \ A).card :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hBdiff : ∀ B ∈ F, (B \ A).card = B.card - 3 := fun B hB => by
    have := Finset.card_sdiff_add_card_inter B A; rw [hBA3 B hB] at this; omega
  have hF_le4 : ∀ B ∈ F, B.card ≤ 4 := by
    intro B hBF; by_contra hgt
    have hB5 : 5 ≤ B.card := by omega
    have hB18 : 18 ≤ B.card * (B.card - 1) - 2 := cost_ge_of_card_ge5 hB5
    have her : 4 * (F.erase B).card ≤ ∑ X ∈ F.erase B, (X.card * (X.card - 1) - 2) := by
      calc 4 * (F.erase B).card = ∑ _X ∈ F.erase B, 4 := by simp [mul_comm]
        _ ≤ ∑ X ∈ F.erase B, (X.card * (X.card - 1) - 2) := Finset.sum_le_sum fun X hX =>
            cost_ge_of_card_ge3 (hL3 X (hFL3 (Finset.mem_erase.mp hX).2))
    have hsp := Finset.add_sum_erase F (fun X => X.card * (X.card - 1) - 2) hBF
    rw [Finset.card_erase_of_mem hBF, hF7] at her
    have hExt_le1 : Ext.card ≤ 1 := by omega
    have hFer3 : ∀ X ∈ F.erase B, X.card = 3 := by
      intro X hX; by_contra hne3
      have hX4 : 4 ≤ X.card := by have := hL3 X (hFL3 (Finset.mem_erase.mp hX).2); omega
      have hsp2 := Finset.add_sum_erase (F.erase B) (fun Y => Y.card * (Y.card - 1) - 2) hX
      have her2 : 4 * ((F.erase B).erase X).card ≤ ∑ Y ∈ (F.erase B).erase X, (Y.card * (Y.card - 1) - 2) := by
        calc 4 * ((F.erase B).erase X).card = ∑ _Y ∈ (F.erase B).erase X, 4 := by simp [mul_comm]
          _ ≤ ∑ Y ∈ (F.erase B).erase X, (Y.card * (Y.card - 1) - 2) := Finset.sum_le_sum fun Y hY =>
              cost_ge_of_card_ge3 (hL3 Y (hFL3 (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2))
      rw [Finset.card_erase_of_mem hX, Finset.card_erase_of_mem hBF, hF7] at her2
      have hX10 : 10 ≤ X.card * (X.card - 1) - 2 := cost_ge_of_card_ge4 hX4
      omega
    have hExt3 : ∀ E ∈ Ext, E.card ≤ 3 := by
      intro E hE; by_contra hgt3
      have hE10 : 10 ≤ E.card * (E.card - 1) - 2 := cost_ge_of_card_ge4 (by omega)
      have hge := Finset.single_le_sum (f := fun X : Finset (Fin 13) => X.card * (X.card - 1) - 2) (fun _ _ => Nat.zero_le _) hE
      omega
    have hsumF_le2 : ∑ X ∈ F, (X \ A).card ≤ 2 := by
      rw [← Finset.add_sum_erase F (fun X => (X \ A).card) hBF, hBdiff B hBF]
      have h0 : ∑ X ∈ F.erase B, (X \ A).card = 0 := Finset.sum_eq_zero fun X hX => by
        rw [hBdiff X (Finset.mem_erase.mp hX).2, hFer3 X hX]; rfl
      have := hle5 B (hFL3 hBF); omega
    have hsumE_le3 : ∑ E ∈ Ext, (E \ A).card ≤ 3 := by
      calc ∑ E ∈ Ext, (E \ A).card ≤ ∑ _E ∈ Ext, 3 := Finset.sum_le_sum fun E hE =>
            (Finset.card_le_card Finset.sdiff_subset).trans (hExt3 E hE)
        _ = 3 * Ext.card := by simp [mul_comm]
        _ ≤ 3 := by omega
    omega
  have hF4_le1 : F4.card ≤ 1 := by
    by_contra hgt1
    have hF4_ge2 : 2 ≤ F4.card := by omega
    have hsumF_eq : ∑ B ∈ F, (B \ A).card = F4.card := by
      have hsp := Finset.sum_filter_add_sum_filter_not F (fun B => 4 ≤ B.card) (fun B => (B \ A).card)
      have h1 : ∑ B ∈ F4, (B \ A).card = F4.card := by
        calc ∑ B ∈ F4, (B \ A).card = ∑ _B ∈ F4, 1 := Finset.sum_congr rfl fun B hB => by
              rw [hBdiff B (Finset.mem_filter.mp hB).1]
              have := (Finset.mem_filter.mp hB).2; have := hF_le4 B (Finset.mem_filter.mp hB).1; omega
          _ = F4.card := by simp
      have h0 : ∑ B ∈ F.filter (fun B => ¬ 4 ≤ B.card), (B \ A).card = 0 := Finset.sum_eq_zero fun B hB => by
        rw [hBdiff B (Finset.mem_filter.mp hB).1]
        have := (Finset.mem_filter.mp hB).2; have := hL3 B (hFL3 (Finset.mem_filter.mp hB).1); omega
      change (∑ B ∈ F4, (B \ A).card) + _ = _ at hsp
      omega
    have hExt3 : ∀ E ∈ Ext, E.card ≤ 3 := by
      intro E hE; by_contra hgt3
      have hE10 : 10 ≤ E.card * (E.card - 1) - 2 := cost_ge_of_card_ge4 (by omega)
      have hge := Finset.single_le_sum (f := fun X : Finset (Fin 13) => X.card * (X.card - 1) - 2) (fun _ _ => Nat.zero_le _) hE
      omega
    have hsumE : ∑ E ∈ Ext, (E \ A).card ≤ 3 * Ext.card := by
      calc ∑ E ∈ Ext, (E \ A).card ≤ ∑ _E ∈ Ext, 3 := Finset.sum_le_sum fun E hE =>
            (Finset.card_le_card Finset.sdiff_subset).trans (hExt3 E hE)
        _ = 3 * Ext.card := by simp [mul_comm]
    omega
  exact ⟨A, hA7, hBA3, fun v hv => (Finset.mem_filter.mp hv).2, hcovA, hEA1, hF4_le1, hF_le4,
    fun h1 => by change Ext.card ≤ 3; omega, by change Ext.card ≤ 4; omega⟩

/- ## Section 2: Proper 7-coloring of `L3` with 3 pure colors and `<= 1` B-block per color -/

lemma exists_7col_three_pure
    {L3 F : Finset (Finset (Fin 13))} {A : Finset (Fin 13)}
    (hFL3 : F ⊆ L3) (hF7 : F.card = 7)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hBA3 : ∀ B ∈ F, (B ∩ A).card = 3)
    (hdA3 : ∀ v ∈ A, (F.filter fun B => v ∈ B).card = 3)
    (hEA1 : ∀ E ∈ L3 \ F, (E ∩ A).card ≤ 1)
    (hF4_le1 : (F.filter fun B => 4 ≤ B.card).card ≤ 1)
    (hExt_t1 : (F.filter fun B => 4 ≤ B.card).card = 1 → (L3 \ F).card ≤ 3)
    (hExt_le4 : (L3 \ F).card ≤ 4) :
    ∃ (c3 : L3 → Fin 7),
      (∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3 X ≠ c3 Y) ∧
      (∀ c : Fin 7, 4 ≤ c.1 → ∀ X : L3, c3 X = c → Disjoint X.1 (Finset.univ \ A)) ∧
      (∀ c : Fin 7, (L3.attach.filter fun X => c3 X = c ∧ (X.1 \ A).Nonempty).card ≤ 1) ∧
      ((Finset.univ.filter fun c : Fin 7 =>
          ((L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 \ A)).card = 1).card ≤ 1) ∧
      (∀ c : Fin 7, ((L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 ∩ A)).card ≤ 4) := by
  set Ext := L3 \ F
  set F4 := F.filter fun B => 4 ≤ B.card
  have hex_eF : ∃ eF : F ≃ Fin 7, ∀ B : F, 4 ≤ B.1.card → eF B = ⟨0, by decide⟩ := by
    by_cases h4ne : F4.Nonempty
    · obtain ⟨B0, hB0⟩ := h4ne
      have hB0F : B0 ∈ F := (Finset.mem_filter.mp hB0).1
      have hF4eq : F4 = {B0} := Finset.eq_of_subset_of_card_le
        (fun x hx => by
          by_contra hne
          have hxB0 : x ≠ B0 := fun h => hne (Finset.mem_singleton.mpr h)
          have h2 : 2 ≤ F4.card := (Finset.card_pair hxB0).symm ▸ Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hB0⟩)
          omega) (by simp; exact ⟨B0, hB0⟩)
      let er := F.erase B0
      have her6 : er.card = 6 := by rw [Finset.card_erase_of_mem hB0F, hF7]
      let e6 : er ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, her6])
      let toF : F → Fin 7 := fun B =>
        if h : B.1 = B0 then ⟨0, by decide⟩ else (e6 ⟨B.1, Finset.mem_erase.mpr ⟨h, B.2⟩⟩).succ
      have htoF_inj : Function.Injective toF := by
        intro X Y heq; dsimp only [toF] at heq
        by_cases hX : X.1 = B0 <;> by_cases hY : Y.1 = B0
        · exact Subtype.ext (hX.trans hY.symm)
        · rw [dif_pos hX, dif_neg hY] at heq; exact (Fin.succ_ne_zero _ heq.symm).elim
        · rw [dif_neg hX, dif_pos hY] at heq; exact (Fin.succ_ne_zero _ heq).elim
        · rw [dif_neg hX, dif_neg hY] at heq
          exact Subtype.ext (congrArg (fun z : er => z.1) (e6.injective (Fin.succ_injective _ heq)))
      refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
        ⟨htoF_inj, by rw [Fintype.card_coe, hF7, Fintype.card_fin]⟩), fun B hB4 => ?_⟩
      have hBB0 : B.1 = B0 := Finset.mem_singleton.mp (hF4eq ▸ Finset.mem_filter.mpr ⟨B.2, hB4⟩)
      simp [Equiv.ofBijective, toF, hBB0]
    · let eF : F ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hF7])
      refine ⟨eF, fun B hB4 => (h4ne ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB4⟩⟩).elim⟩
  obtain ⟨eF, heF4⟩ := hex_eF
  -- Allowed target colors for Ext: if F4.card = 1, forbid color 0 so color 0 has ONLY F4's unique block!
  let Pool : Finset (Fin 7) := if F4.card = 1 then Finset.univ.erase ⟨0, by decide⟩ else Finset.univ
  have hPool_card : Pool.card = if F4.card = 1 then 6 else 7 := by
    dsimp only [Pool]; split_ifs <;> simp
  have havail : ∀ E ∈ Ext, (if F4.card = 1 then 3 else 4) ≤
      (Pool.filter fun c : Fin 7 => Disjoint E (eF.symm c).1).card := by
    intro E hE
    -- For every c in Pool, (eF.symm c).1 has card 3, hence (eF.symm c).1 ⊆ A!
    have hPool_subA : ∀ c ∈ Pool, (eF.symm c).1 ⊆ A := by
      intro c hc
      have hnot4 : ¬ 4 ≤ (eF.symm c).1.card := by
        intro h4
        have hF41 : F4.card = 1 := by
          have : 1 ≤ F4.card := Finset.card_pos.mpr ⟨(eF.symm c).1, Finset.mem_filter.mpr ⟨(eF.symm c).2, h4⟩⟩
          omega
        have hc0 : c = ⟨0, by decide⟩ := by
          have := heF4 (eF.symm c) h4; simpa using this
        dsimp only [Pool] at hc; rw [if_pos hF41] at hc
        exact (Finset.mem_erase.mp hc).1 hc0
      have h1 := Finset.card_sdiff_add_card_inter (eF.symm c).1 A
      rw [hBA3 _ (eF.symm c).2] at h1
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    let Bad := Pool.filter fun c => (E ∩ (eF.symm c).1).Nonempty
    have hBad_le3 : Bad.card ≤ 3 := by
      by_cases hEA0 : (E ∩ A).card = 0
      · have he : E ∩ A = ∅ := Finset.card_eq_zero.mp hEA0
        have h0 : Bad = ∅ := by
          ext c; simp only [Bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc ⟨v, hv⟩
          have hvEA : v ∈ E ∩ A := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hPool_subA c hc (Finset.mem_inter.mp hv).2⟩
          rw [he] at hvEA; exact Finset.notMem_empty _ hvEA
        rw [h0]; simp
      · have hEA1' : (E ∩ A).card = 1 := by have := hEA1 E hE; omega
        obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hEA1'
        have haA : a ∈ A := (Finset.mem_inter.mp (haeq ▸ Finset.mem_singleton_self a)).2
        have hsub : Bad.image (fun c => (eF.symm c).1) ⊆ F.filter fun B => a ∈ B := by
          intro B hB; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
          have hc' := Finset.mem_filter.mp hc
          obtain ⟨v, hv⟩ := hc'.2
          have hvEA : v ∈ E ∩ A := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hPool_subA c hc'.1 (Finset.mem_inter.mp hv).2⟩
          have hva : v = a := Finset.mem_singleton.mp (haeq ▸ hvEA)
          exact Finset.mem_filter.mpr ⟨(eF.symm c).2, hva ▸ (Finset.mem_inter.mp hv).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun c1 c2 h => eF.symm.injective (Subtype.ext h)), hdA3 a haA] at hle
        exact hle
    have hcomp : (Pool.filter fun c => Disjoint E (eF.symm c).1).card + Bad.card = Pool.card := by
      have heq : Pool.filter (fun c => Disjoint E (eF.symm c).1) = Pool.filter fun c => ¬ (E ∩ (eF.symm c).1).Nonempty := by
        ext c; simp [Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty]
      rw [heq, add_comm]; exact Finset.card_filter_add_card_filter_not _
    split_ifs at hPool_card ⊢ <;> omega
  -- Greedy injection g : Ext -> Pool!
  have hex_g : ∃ g : Finset (Fin 13) → Fin 7,
      (∀ E ∈ Ext, g E ∈ Pool ∧ Disjoint E (eF.symm (g E)).1) ∧ Set.InjOn g Ext := by
    have hstep : ∀ S ⊆ Ext, ∃ g : Finset (Fin 13) → Fin 7,
        (∀ E ∈ S, g E ∈ Pool ∧ Disjoint E (eF.symm (g E)).1) ∧ Set.InjOn g S := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; exact ⟨fun _ => ⟨0, by decide⟩, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert E S hES ih =>
        intro hsub
        obtain ⟨g0, hg0, hinj0⟩ := ih ((Finset.subset_insert E S).trans hsub)
        have hEExt : E ∈ Ext := hsub (Finset.mem_insert_self E S)
        have hScard : S.card < (if F4.card = 1 then 3 else 4) := by
          have h1 : S.card + 1 ≤ Ext.card := by
            rw [← Finset.card_insert_of_notMem hES]; exact Finset.card_le_card hsub
          split_ifs with h41
          · have := hExt_t1 h41; omega
          · omega
        have hfree : ((Pool.filter fun c : Fin 7 => Disjoint E (eF.symm c).1) \ S.image g0).Nonempty := by
          refine Finset.card_pos.mp ?_
          have h1 := havail E hEExt
          have h2 : (S.image g0).card ≤ S.card := Finset.card_image_le
          have h3 := Finset.card_sdiff_add_card_inter (Pool.filter fun c : Fin 7 => Disjoint E (eF.symm c).1) (S.image g0)
          have h4 : ((Pool.filter fun c : Fin 7 => Disjoint E (eF.symm c).1) ∩ S.image g0).card ≤ (S.image g0).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨cE, hcE⟩ := hfree
        refine ⟨fun X => if X = E then cE else g0 X, ?_, ?_⟩
        · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hXS
          · simp [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hcE).1).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hcE).1).2]
          · have hXE : X ≠ E := fun h => hES (h ▸ hXS)
            simp [hXE, hg0 X hXS]
        · intro X hX Y hY heq
          dsimp only at heq
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX) with hXE | hXS <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with hYE | hYS
          · exact hXE.trans hYE.symm
          · have hYne : Y ≠ E := fun h => hES (h ▸ hYS)
            rw [if_pos hXE, if_neg hYne] at heq
            exact ((Finset.mem_sdiff.mp hcE).2 (heq ▸ Finset.mem_image_of_mem g0 hYS)).elim
          · have hXne : X ≠ E := fun h => hES (h ▸ hXS)
            rw [if_neg hXne, if_pos hYE] at heq
            exact ((Finset.mem_sdiff.mp hcE).2 (heq.symm ▸ Finset.mem_image_of_mem g0 hXS)).elim
          · have hXne : X ≠ E := fun h => hES (h ▸ hXS)
            have hYne : Y ≠ E := fun h => hES (h ▸ hYS)
            rw [if_neg hXne, if_neg hYne] at heq
            exact hinj0 (Finset.mem_coe.mpr hXS) (Finset.mem_coe.mpr hYS) heq
    exact hstep Ext Subset.rfl
  obtain ⟨g, hg_mem, hg_inj⟩ := hex_g
  let Used : Finset (Fin 7) := Ext.image g ∪ (if F4.card = 1 then {⟨0, by decide⟩} else ∅)
  have hUsed_le4 : Used.card ≤ 4 := by
    have h1 : Used.card ≤ (Ext.image g).card + (if F4.card = 1 then ({⟨0, by decide⟩} : Finset (Fin 7)) else ∅).card :=
      Finset.card_union_le (Ext.image g) (if F4.card = 1 then {⟨0, by decide⟩} else ∅)
    have h2 : (Ext.image g).card ≤ Ext.card := Finset.card_image_le
    split_ifs at h1 with h41
    · have := hExt_t1 h41; simp at h1; omega
    · simp at h1; omega
  let Pure : Finset (Fin 7) := Finset.univ \ Used
  have hPure_ge3 : 3 ≤ Pure.card := by
    dsimp only [Pure]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨P3, hP3sub, hP3card⟩ := Finset.exists_subset_card_eq hPure_ge3
  let Rest4 : Finset (Fin 7) := Finset.univ \ P3
  have hRest4_card : Rest4.card = 4 := by
    dsimp only [Rest4]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hP3card]
  let e4 : Rest4 ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest4_card])
  let e3 : P3 ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP3card])
  let perm : Fin 7 → Fin 7 := fun c =>
    if hc : c ∈ P3 then ⟨4 + (e3 ⟨c, hc⟩).1, by omega⟩
    else ⟨(e4 ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩).1, by omega⟩
  have hperm_inj : Function.Injective perm := by
    intro c1 c2 heq; dsimp only [perm] at heq
    by_cases h1 : c1 ∈ P3 <;> by_cases h2 : c2 ∈ P3
    · rw [dif_pos h1, dif_pos h2] at heq
      have hv := Fin.val_eq_of_eq heq; simp only at hv
      have he3eq : e3 ⟨c1, h1⟩ = e3 ⟨c2, h2⟩ := Fin.ext (by omega)
      exact congrArg (fun z : P3 => z.1) (e3.injective he3eq)
    · rw [dif_pos h1, dif_neg h2] at heq; have hv := Fin.val_eq_of_eq heq; simp only at hv; omega
    · rw [dif_neg h1, dif_pos h2] at heq; have hv := Fin.val_eq_of_eq heq; simp only at hv; omega
    · rw [dif_neg h1, dif_neg h2] at heq; have hv := Fin.val_eq_of_eq heq; simp only at hv
      exact congrArg (fun z : Rest4 => z.1) (e4.injective (Fin.ext hv))
  let c0 : L3 → Fin 7 := fun X => if hF : X.1 ∈ F then eF ⟨X.1, hF⟩ else g X.1
  let c3 : L3 → Fin 7 := fun X => perm (c0 X)
  have hc0_prop : ∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c0 X ≠ c0 Y := by
    intro X Y hne hmeet heq; dsimp only [c0] at heq
    by_cases hX : X.1 ∈ F <;> by_cases hY : Y.1 ∈ F
    · rw [dif_pos hX, dif_pos hY] at heq
      exact hne (Subtype.ext (congrArg (fun z : F => z.1) (eF.injective heq)))
    · rw [dif_pos hX, dif_neg hY] at heq
      have hd := (hg_mem Y.1 (Finset.mem_sdiff.mpr ⟨Y.2, hY⟩)).2
      rw [← heq, Equiv.symm_apply_apply] at hd
      exact Finset.disjoint_iff_ne.mp hd.symm _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
    · rw [dif_neg hX, dif_pos hY] at heq
      have hd := (hg_mem X.1 (Finset.mem_sdiff.mpr ⟨X.2, hX⟩)).2
      rw [heq, Equiv.symm_apply_apply] at hd
      exact Finset.disjoint_iff_ne.mp hd _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
    · rw [dif_neg hX, dif_neg hY] at heq
      exact hne (Subtype.ext (hg_inj (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨X.2, hX⟩)) (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Y.2, hY⟩)) heq))
  refine ⟨c3, fun X Y hne hmeet heq => hc0_prop X Y hne hmeet (hperm_inj heq),
    fun c hc4 X hXc => ?_, fun c => ?_, ?_, fun c => ?_⟩
  · have hP3m : c0 X ∈ P3 := by
      by_contra hnot
      have : (perm (c0 X)).1 < 4 := by dsimp only [perm]; rw [dif_neg hnot]; exact (e4 _).2
      rw [← hXc] at hc4; dsimp only [c3] at hc4; omega
    have hnotU : c0 X ∉ Used := (Finset.mem_sdiff.mp (hP3sub hP3m)).2
    have hXF : X.1 ∈ F := by
      by_contra hnotF; apply hnotU; dsimp only [c0]; rw [dif_neg hnotF]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem g (Finset.mem_sdiff.mpr ⟨X.2, hnotF⟩))
    have hXnot4 : ¬ 4 ≤ X.1.card := by
      intro h4
      have hF41 : F4.card = 1 := by
        have : 1 ≤ F4.card := Finset.card_pos.mpr ⟨X.1, Finset.mem_filter.mpr ⟨hXF, h4⟩⟩; omega
      have hc00 : c0 X = ⟨0, by decide⟩ := by dsimp only [c0]; rw [dif_pos hXF]; exact heF4 ⟨X.1, hXF⟩ h4
      apply hnotU; dsimp only [Used]; rw [hc00]; exact Finset.mem_union_right _ (by simp [hF41])
    have hXsubA : X.1 ⊆ A := by
      have h1 := Finset.card_sdiff_add_card_inter X.1 A; rw [hBA3 X.1 hXF] at h1
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    exact Finset.disjoint_sdiff.mono_left hXsubA
  · -- At most 1 block in color c meets Bset = univ \ A!
    by_contra hgt1
    obtain ⟨X1, hX1, X2, hX2, hX12⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (L3.attach.filter fun X => c3 X = c ∧ (X.1 \ A).Nonempty).card)
    have h1 := (Finset.mem_filter.mp hX1).2; have h2 := (Finset.mem_filter.mp hX2).2
    have heq := hperm_inj (h1.1.trans h2.1.symm)
    dsimp only [c0] at heq
    by_cases h1F : X1.1 ∈ F <;> by_cases h2F : X2.1 ∈ F
    · rw [dif_pos h1F, dif_pos h2F] at heq
      exact hX12 (Subtype.ext (congrArg (fun z : F => z.1) (eF.injective heq)))
    · rw [dif_pos h1F, dif_neg h2F] at heq
      have h1_4 : 4 ≤ X1.1.card := by
        have h := Finset.card_sdiff_add_card_inter X1.1 A; rw [hBA3 X1.1 h1F] at h
        have := Finset.card_pos.mpr h1.2; omega
      have hF41 : F4.card = 1 := by
        have : 1 ≤ F4.card := Finset.card_pos.mpr ⟨X1.1, Finset.mem_filter.mpr ⟨h1F, h1_4⟩⟩; omega
      have hg0 : g X2.1 = ⟨0, by decide⟩ := heq.symm.trans (heF4 ⟨X1.1, h1F⟩ h1_4)
      have hpool := (hg_mem X2.1 (Finset.mem_sdiff.mpr ⟨X2.2, h2F⟩)).1
      dsimp only [Pool] at hpool; rw [if_pos hF41, hg0] at hpool
      exact (Finset.mem_erase.mp hpool).1 rfl
    · rw [dif_neg h1F, dif_pos h2F] at heq
      have h2_4 : 4 ≤ X2.1.card := by
        have h := Finset.card_sdiff_add_card_inter X2.1 A; rw [hBA3 X2.1 h2F] at h
        have := Finset.card_pos.mpr h2.2; omega
      have hF41 : F4.card = 1 := by
        have : 1 ≤ F4.card := Finset.card_pos.mpr ⟨X2.1, Finset.mem_filter.mpr ⟨h2F, h2_4⟩⟩; omega
      have hg0 : g X1.1 = ⟨0, by decide⟩ := heq.trans (heF4 ⟨X2.1, h2F⟩ h2_4)
      have hpool := (hg_mem X1.1 (Finset.mem_sdiff.mpr ⟨X1.2, h1F⟩)).1
      dsimp only [Pool] at hpool; rw [if_pos hF41, hg0] at hpool
      exact (Finset.mem_erase.mp hpool).1 rfl
    · rw [dif_neg h1F, dif_neg h2F] at heq
      exact hX12 (Subtype.ext (hg_inj (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨X1.2, h1F⟩)) (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨X2.2, h2F⟩)) heq))
  · -- At most 1 color c has |(biUnion (X \ A))| = 1!
    have hsub : (Finset.univ.filter fun c : Fin 7 =>
        ((L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 \ A)).card = 1) ⊆ {perm ⟨0, by decide⟩} := by
      intro c hc
      rw [Finset.mem_singleton]
      have hc1 := (Finset.mem_filter.mp hc).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 \ A)).card)
      obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp hv
      have hXc := (Finset.mem_filter.mp hXf).2
      by_cases hXF : X.1 ∈ F
      · have hX4 : 4 ≤ X.1.card := by
          have h1 := Finset.card_sdiff_add_card_inter X.1 A
          have hpos : 1 ≤ (X.1 \ A).card := Finset.card_pos.mpr ⟨v, hvX⟩
          rw [hBA3 X.1 hXF] at h1; omega
        rw [← hXc]; dsimp only [c3, c0]; rw [dif_pos hXF, heF4 ⟨X.1, hXF⟩ hX4]
      · exfalso
        have hE2 : 2 ≤ (X.1 \ A).card := by
          have h1 := Finset.card_sdiff_add_card_inter X.1 A
          have hle1 := hEA1 X.1 (Finset.mem_sdiff.mpr ⟨X.2, hXF⟩)
          have hge3 := hL3 X.1 X.2
          omega
        have hle := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun Y : L3 => Y.1 \ A) hXf)
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · -- Each color c hits A in <= 4 vertices (3 from its unique Fano line + <= 1 from its <= 1 extra block)!
    let Cls := L3.attach.filter fun X => c3 X = c
    let ClsF := Cls.filter fun X => X.1 ∈ F
    let ClsE := Cls.filter fun X => X.1 ∉ F
    have hClsF_le1 : ClsF.card ≤ 1 := by
      by_contra hgt1
      obtain ⟨X1, h1, X2, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < ClsF.card)
      have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
      have heq := hperm_inj (hc1.trans hc2.symm)
      dsimp only [c0] at heq; rw [dif_pos hf1, dif_pos hf2] at heq
      exact h12 (Subtype.ext (congrArg (fun z : F => z.1) (eF.injective heq)))
    have hClsE_le1 : ClsE.card ≤ 1 := by
      by_contra hgt1
      obtain ⟨X1, h1, X2, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < ClsE.card)
      have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
      have heq := hperm_inj (hc1.trans hc2.symm)
      dsimp only [c0] at heq; rw [dif_neg hf1, dif_neg hf2] at heq
      exact h12 (Subtype.ext (hg_inj (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨X1.2, hf1⟩)) (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨X2.2, hf2⟩)) heq))
    have hsub : Cls.biUnion (fun X => X.1 ∩ A) ⊆ ClsF.biUnion (fun X => X.1 ∩ A) ∪ ClsE.biUnion (fun X => X.1 ∩ A) := by
      intro v hv; obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hv
      by_cases hXF : X.1 ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hXF⟩, hvX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hXF⟩, hvX⟩)
    have hF3 : (ClsF.biUnion fun X => X.1 ∩ A).card ≤ 3 := by
      calc (ClsF.biUnion fun X => X.1 ∩ A).card ≤ ∑ X ∈ ClsF, (X.1 ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ ClsF, 3 := Finset.sum_le_sum fun X hX => by rw [hBA3 X.1 (Finset.mem_filter.mp hX).2]
        _ = 3 * ClsF.card := by simp [mul_comm]
        _ ≤ 3 := by omega
    have hE1 : (ClsE.biUnion fun X => X.1 ∩ A).card ≤ 1 := by
      calc (ClsE.biUnion fun X => X.1 ∩ A).card ≤ ∑ X ∈ ClsE, (X.1 ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ ClsE, 1 := Finset.sum_le_sum fun X hX => hEA1 X.1 (Finset.mem_sdiff.mpr ⟨X.2, (Finset.mem_filter.mp hX).2⟩)
        _ = ClsE.card := by simp
        _ ≤ 1 := hClsE_le1
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/- ## Section 3: `Fin 6` list-edge-coloring lemma via 4-matching local opt + Fournier (`C = 3`) -/

private def ValidFourM (H : Finset (Finset (Fin 6))) (S : Fin 4 → Finset (Fin 6))
    (M : Fin 4 → Finset (Finset (Fin 6))) : Prop :=
  (∀ i, M i ⊆ H) ∧
  (∀ i, ∀ e ∈ M i, Disjoint e (S i)) ∧
  (∀ i, ∀ e1 ∈ M i, ∀ e2 ∈ M i, e1 ≠ e2 → Disjoint e1 e2) ∧
  (∀ i j, i ≠ j → Disjoint (M i) (M j))

private def remEdges (H : Finset (Finset (Fin 6))) (M : Fin 4 → Finset (Finset (Fin 6))) :
    Finset (Finset (Fin 6)) :=
  H \ Finset.univ.biUnion M

private def degRem (H : Finset (Finset (Fin 6))) (M : Fin 4 → Finset (Finset (Fin 6)))
    (v : Fin 6) : ℕ :=
  ((remEdges H M).filter fun e => v ∈ e).card

private def scoreM (H : Finset (Finset (Fin 6))) (M : Fin 4 → Finset (Finset (Fin 6))) : ℕ :=
  10000 * (∑ v : Fin 6, (degRem H M v - 2)) +
  100 * (∑ v : Fin 6, degRem H M v * degRem H M v) +
  (∑ v : Fin 6, degRem H M v)

set_option maxHeartbeats 1600000 in
/-- Coloring of `H = K_6 \ union K(S_i)` with 7 colors avoiding `S_0..S_3` (colors `4, 5, 6` pure). -/
lemma color_G2_B (S : Fin 4 → Finset (Fin 6))
    (hlin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hcov : ∀ v : Fin 6, ∃ i, v ∈ S i)
    (h1 : (Finset.univ.filter fun i : Fin 4 => (S i).card = 1).card ≤ 1)
    (H : Finset (Finset (Fin 6)))
    (hH2 : ∀ e ∈ H, e.card = 2)
    (hH_noS : ∀ e ∈ H, ∀ i : Fin 4, ¬ e ⊆ S i) :
    ∃ c : H → Fin 7,
      (∀ e1 e2 : H, e1 ≠ e2 → (e1.1 ∩ e2.1).Nonempty → c e1 ≠ c e2) ∧
      (∀ e : H, ∀ i : Fin 4, (c e).1 = i.1 → Disjoint e.1 (S i)) := by
  -- Every vertex v in Fin 6 has deg_H(v) <= 5 - sum_{i: v in S_i} (|S_i| - 1)!
  have hdegH_le : ∀ v : Fin 6,
      (H.filter fun e => v ∈ e).card + ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => v ∈ S i), ((S i).card - 1) ≤ 5 := by
    intro v
    let Ev := H.filter fun e => v ∈ e
    set Si := Finset.univ.filter fun i : Fin 4 => v ∈ S i
    let Nv : Finset (Fin 6) := Ev.biUnion fun e => e.erase v
    let Sv : Finset (Fin 6) := Si.biUnion fun i => (S i).erase v
    have hNv_card : Nv.card = Ev.card := by
      have hpw : (Ev : Set (Finset (Fin 6))).PairwiseDisjoint (fun e => e.erase v) := by
        intro e1 h1 e2 h2 hne
        change Disjoint (e1.erase v) (e2.erase v)
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have huv : u ≠ v := (Finset.mem_erase.mp hu1).1
        have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
        have hsub1 : ({u, v} : Finset (Fin 6)) ⊆ e1 :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hu1).2, Finset.singleton_subset_iff.mpr h1'.2⟩
        have hsub2 : ({u, v} : Finset (Fin 6)) ⊆ e2 :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hu2).2, Finset.singleton_subset_iff.mpr h2'.2⟩
        have he1 : ({u, v} : Finset (Fin 6)) = e1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair huv, hH2 e1 h1'.1])
        have he2 : ({u, v} : Finset (Fin 6)) = e2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair huv, hH2 e2 h2'.1])
        exact hne (he1.symm.trans he2)
      rw [Finset.card_biUnion hpw]
      calc ∑ e ∈ Ev, (e.erase v).card = ∑ _e ∈ Ev, 1 := Finset.sum_congr rfl fun e he => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, hH2 e (Finset.mem_filter.mp he).1]
        _ = Ev.card := by simp
    have hSv_card : Sv.card = ∑ i ∈ Si, ((S i).card - 1) := by
      have hpw : (Si : Set (Fin 4)).PairwiseDisjoint (fun i => (S i).erase v) := by
        intro i1 h1 i2 h2 hne
        change Disjoint ((S i1).erase v) ((S i2).erase v)
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have hsub : ({v, u} : Finset (Fin 6)) ⊆ S i1 ∩ S i2 :=
          Finset.insert_subset_iff.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩,
             Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu1).2, (Finset.mem_erase.mp hu2).2⟩)⟩
        have h2 : 2 ≤ (S i1 ∩ S i2).card := (Finset.card_pair (Finset.mem_erase.mp hu1).1.symm).symm ▸ Finset.card_le_card hsub
        have := hlin i1 i2 hne; omega
      rw [Finset.card_biUnion hpw]
      exact Finset.sum_congr rfl fun i hi => Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint Nv Sv := by
      rw [Finset.disjoint_left]; intro u huN huS
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp huN
      obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huS
      have hsub : e ⊆ S i := by
        have huv : u ≠ v := (Finset.mem_erase.mp hue).1
        have hpair : ({u, v} : Finset (Fin 6)) = e := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hue).2, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).2⟩)
          (by rw [Finset.card_pair huv, hH2 e (Finset.mem_filter.mp he).1])
        rw [← hpair]
        exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hui).2, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hi).2⟩
      exact hH_noS e (Finset.mem_filter.mp he).1 i hsub
    have hsub5 : Nv ∪ Sv ⊆ Finset.univ.erase v := by
      refine Finset.union_subset ?_ ?_
      · intro u hu; obtain ⟨_, _, hue⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hue).1, Finset.mem_univ u⟩
      · intro u hu; obtain ⟨_, _, hui⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hui).1, Finset.mem_univ u⟩
    have hle5 := Finset.card_le_card hsub5
    rw [Finset.card_union_of_disjoint hdisj, hNv_card, hSv_card,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle5
    exact hle5
  -- Pick ValidFourM M minimizing scoreM H M (maximizing 1000000 - scoreM H M)!
  have hscore_le : ∀ M : Fin 4 → Finset (Finset (Fin 6)), scoreM H M ≤ 1000000 := by
    intro M
    have hdeg_le5 : ∀ v : Fin 6, degRem H M v ≤ 5 := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (by have := hdegH_le v; omega)
    have hs1 : ∑ v : Fin 6, (degRem H M v - 2) ≤ 18 :=
      (Finset.sum_le_sum fun v _ => by have := hdeg_le5 v; omega : _ ≤ ∑ _v : Fin 6, 3).trans (by simp)
    have hs2 : ∑ v : Fin 6, degRem H M v * degRem H M v ≤ 150 :=
      (Finset.sum_le_sum fun v _ => by have := hdeg_le5 v; nlinarith : _ ≤ ∑ _v : Fin 6, 25).trans (by simp)
    have hs3 : ∑ v : Fin 6, degRem H M v ≤ 30 :=
      (Finset.sum_le_sum fun v _ => hdeg_le5 v : _ ≤ ∑ _v : Fin 6, 5).trans (by simp)
    dsimp only [scoreM]; omega
  have hex_opt : ∃ M : Fin 4 → Finset (Finset (Fin 6)), ValidFourM H S M ∧
      ∀ M' : Fin 4 → Finset (Finset (Fin 6)), ValidFourM H S M' → scoreM H M ≤ scoreM H M' := by
    have hne : ∃ M : Fin 4 → Finset (Finset (Fin 6)), ValidFourM H S M :=
      ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => Finset.disjoint_empty_left _⟩
    let vals : Finset ℕ := (Finset.range 1000001).filter fun m => ∃ M, ValidFourM H S M ∧ scoreM H M = m
    have hvals_ne : vals.Nonempty := by
      obtain ⟨M0, hM0⟩ := hne
      exact ⟨scoreM H M0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hscore_le M0; omega), M0, hM0, rfl⟩⟩
    obtain ⟨M, hM, hMm⟩ := (Finset.mem_filter.mp (Finset.min'_mem vals hvals_ne)).2
    refine ⟨M, hM, fun M' hM' => ?_⟩
    rw [hMm]
    exact Finset.min'_le vals (scoreM H M') (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hscore_le M'; omega), M', hM', rfl⟩)
  obtain ⟨M, hM, hMopt⟩ := hex_opt
  set Erem := remEdges H M
  let d : Fin 6 → ℕ := degRem H M
  -- Free(v) = colors i in Fin 4 where v ∉ S i and v is unmatched in M i.
  let Free : Fin 6 → Finset (Fin 4) := fun v =>
    Finset.univ.filter fun i => v ∉ S i ∧ ∀ e ∈ M i, v ∉ e
  -- Number of matched colors at v equals deg_H(v) - d(v)!
  have hdeg_split : ∀ v : Fin 6,
      d v + (Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e).card = (H.filter fun e => v ∈ e).card := by
    intro v
    have hdisj : Disjoint (Erem.filter fun e => v ∈ e) ((Finset.univ.biUnion M).filter fun e => v ∈ e) :=
      Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hu : (Erem.filter fun e => v ∈ e) ∪ ((Finset.univ.biUnion M).filter fun e => v ∈ e) = H.filter fun e => v ∈ e := by
      ext e; simp only [Erem, remEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨⟨he, _⟩, hv⟩ | ⟨⟨i, hi⟩, hv⟩)
        · exact ⟨he, hv⟩
        · exact ⟨hM.1 i hi, hv⟩
      · rintro ⟨he, hv⟩
        by_cases hm : ∃ i, e ∈ M i
        · exact Or.inr ⟨hm, hv⟩
        · exact Or.inl ⟨⟨he, hm⟩, hv⟩
    have hbi : ((Finset.univ.biUnion M).filter fun e => v ∈ e).card =
        (Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e).card := by
      refine Finset.card_bij (fun e he => (Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1).choose) ?_ ?_ ?_
      · intro e he
        have he' := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_biUnion.mp he'.1).choose_spec.2, he'.2⟩
      · intro e1 he1 e2 he2 heq
        have h1' := Finset.mem_filter.mp he1; have h2' := Finset.mem_filter.mp he2
        set i := (Finset.mem_biUnion.mp h1'.1).choose
        have hm1 : e1 ∈ M i := (Finset.mem_biUnion.mp h1'.1).choose_spec.2
        have hm2 : e2 ∈ M i := heq ▸ (Finset.mem_biUnion.mp h2'.1).choose_spec.2
        by_contra hne
        exact Finset.disjoint_left.mp (hM.2.2.1 i e1 hm1 e2 hm2 hne) h1'.2 h2'.2
      · intro i hi
        obtain ⟨e, heMi, hve⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heMi⟩, hve⟩, ?_⟩
        set j := (Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heMi⟩)).choose
        have heMj : e ∈ M j := (Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heMi⟩)).choose_spec.2
        by_contra hne
        exact Finset.disjoint_left.mp (hM.2.2.2 j i hne) heMj heMi
    rw [← hu, Finset.card_union_of_disjoint hdisj, hbi]; rfl
  -- Free(v).card + matched(v) + #{i : v in S i} = 4!
  have hFree_sum : ∀ v : Fin 6,
      (Free v).card + (Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e).card +
      (Finset.univ.filter fun i : Fin 4 => v ∈ S i).card = 4 := by
    intro v
    let A1 := Free v
    let A2 := Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e
    let A3 := Finset.univ.filter fun i : Fin 4 => v ∈ S i
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2.2 e he hve
    have hd13 : Disjoint A1 A3 := by
      rw [Finset.disjoint_left]; intro i h1 h3
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2
    have hd23 : Disjoint A2 A3 := by
      rw [Finset.disjoint_left]; intro i h2 h3
      obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp h2).2
      exact Finset.disjoint_left.mp (hM.2.1 i e he) hve (Finset.mem_filter.mp h3).2
    have hu : A1 ∪ A2 ∪ A3 = Finset.univ := by
      ext i; simp only [A1, A2, A3, Free, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hS : v ∈ S i
      · exact Or.inr hS
      · by_cases hm : ∃ e ∈ M i, v ∈ e
        · exact Or.inl (Or.inr hm)
        · push Not at hm; exact Or.inl (Or.inl ⟨hS, hm⟩)
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), hu]
    simp
  -- Unique possible size-1 set index i1 (if any) and its element w0:
  let isSingleV : Fin 6 → Prop := fun v => ∃ i : Fin 4, S i = {v}
  have hSingle_uniq : ∀ u v : Fin 6, isSingleV u → isSingleV v → u = v := by
    rintro u v ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by
      by_contra hne
      have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => (S k).card = 1).card :=
        (Finset.card_pair hne).symm ▸ Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; simp⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hj]; simp⟩)⟩)
      omega
    subst hij
    exact Finset.singleton_injective (hi.symm.trans hj)
  -- Key Free-set lower bound: |Free v| >= d v - 1 if ¬ isSingleV v, and >= d v - 2 always!
  have hFree_ge : ∀ v : Fin 6,
      (¬ isSingleV v → d v ≤ (Free v).card + 1) ∧ d v ≤ (Free v).card + 2 := by
    intro v
    have hdh := hdegH_le v
    have hsp := hdeg_split v
    have hfs := hFree_sum v
    set Si := Finset.univ.filter fun i : Fin 4 => v ∈ S i
    have hge_non1 : ∀ hns : ¬ isSingleV v, Si.card ≤ ∑ i ∈ Si, ((S i).card - 1) := by
      intro hns
      calc Si.card = ∑ _i ∈ Si, 1 := by simp
        _ ≤ ∑ i ∈ Si, ((S i).card - 1) := Finset.sum_le_sum fun i hi => by
            have hvS : v ∈ S i := (Finset.mem_filter.mp hi).2
            have hne1 : (S i).card ≠ 1 := fun hc1 => by
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
              have hvx : v = x := Finset.mem_singleton.mp (hx ▸ hvS)
              exact hns ⟨i, hvx ▸ hx⟩
            have hpos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨v, hvS⟩
            omega
    have hge_all : Si.card - 1 ≤ ∑ i ∈ Si, ((S i).card - 1) := by
      by_cases hns : isSingleV v
      · obtain ⟨i0, hi0⟩ := hns
        have hi0m : i0 ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi0]; simp⟩
        rw [← Finset.add_sum_erase Si (fun i => (S i).card - 1) hi0m]
        have her : (Si.erase i0).card ≤ ∑ i ∈ Si.erase i0, ((S i).card - 1) := by
          calc (Si.erase i0).card = ∑ _i ∈ Si.erase i0, 1 := by simp
            _ ≤ ∑ i ∈ Si.erase i0, ((S i).card - 1) := Finset.sum_le_sum fun i hi => by
                have hi' := Finset.mem_erase.mp hi
                have hvS : v ∈ S i := (Finset.mem_filter.mp hi'.2).2
                have hne1 : (S i).card ≠ 1 := fun hc1 => by
                  have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => (S k).card = 1).card :=
                    (Finset.card_pair hi'.1).symm ▸ Finset.card_le_card
                      (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc1⟩,
                        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by rw [hi0]; simp⟩)⟩)
                  omega
                have hpos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨v, hvS⟩
                omega
        rw [Finset.card_erase_of_mem hi0m] at her; omega
      · have := hge_non1 hns; omega
    exact ⟨fun hns => by have := hge_non1 hns; omega, by omega⟩
  -- 1-edge ADD obstruction: if {u, v} ∈ Erem then Free u and Free v are DISJOINT!
  have hFree_disj : ∀ e ∈ Erem, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → Disjoint (Free u) (Free v) := by
    intro e he u hue v hve huv
    rw [Finset.disjoint_left]; intro i hui hvi
    have heH : e ∈ H := (Finset.mem_sdiff.mp he).1
    have henotM : ∀ j, e ∉ M j := fun j hj => (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have he_eq : e = {u, v} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hue, Finset.singleton_subset_iff.mpr hve⟩)
      (by rw [Finset.card_pair huv, hH2 e heH])).symm
    let M' : Fin 4 → Finset (Finset (Fin 6)) := fun j => if j = i then insert e (M i) else M j
    have hM' : ValidFourM H S M' := by
      refine ⟨fun j => ?_, fun j f hf => ?_, fun j f1 hf1 f2 hf2 hne => ?_, fun j1 j2 hne => ?_⟩
      · dsimp only [M']; split_ifs
        · exact Finset.insert_subset heH (hM.1 i)
        · exact hM.1 j
      · dsimp only [M'] at hf; split_ifs at hf with hj
        · rw [hj]; rcases Finset.mem_insert.mp hf with rfl | hfM
          · rw [he_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
            exact ⟨(Finset.mem_filter.mp hui).2.1, (Finset.mem_filter.mp hvi).2.1⟩
          · exact hM.2.1 i f hfM
        · exact hM.2.1 j f hf
      · dsimp only [M'] at hf1 hf2; split_ifs at hf1 hf2 with hj
        · rcases Finset.mem_insert.mp hf1 with rfl | h1 <;> rcases Finset.mem_insert.mp hf2 with rfl | h2
          · exact (hne rfl).elim
          · rw [he_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
            exact ⟨(Finset.mem_filter.mp hui).2.2 f2 h2, (Finset.mem_filter.mp hvi).2.2 f2 h2⟩
          · rw [he_eq, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
            exact ⟨(Finset.mem_filter.mp hui).2.2 f1 h1, (Finset.mem_filter.mp hvi).2.2 f1 h1⟩
          · exact hM.2.2.1 i f1 h1 f2 h2 hne
        · exact hM.2.2.1 j f1 hf1 f2 hf2 hne
      · dsimp only [M']
        by_cases hj1 : j1 = i <;> by_cases hj2 : j2 = i
        · exact (hne (hj1.trans hj2.symm)).elim
        · rw [if_pos hj1, if_neg hj2]; exact Finset.disjoint_insert_left.mpr ⟨henotM j2, hM.2.2.2 i j2 (hj1 ▸ hne)⟩
        · rw [if_neg hj1, if_pos hj2]; exact Finset.disjoint_insert_right.mpr ⟨henotM j1, hM.2.2.2 j1 i (hj2 ▸ hne)⟩
        · rw [if_neg hj1, if_neg hj2]; exact hM.2.2.2 j1 j2 hne
    -- Erem' = Erem.erase e, so degRem strictly drops at u and v and stays equal elsewhere -> scoreM strictly drops!
    have hrem' : remEdges H M' = Erem.erase e := by
      ext f; simp only [remEdges, Erem, M', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hfH, hnot⟩
        refine ⟨fun hfe => hnot ⟨i, by simp [hfe]⟩, hfH, fun ⟨j, hj⟩ => hnot ⟨j, ?_⟩⟩
        split_ifs with hji
        · exact Finset.mem_insert_of_mem (hji ▸ hj)
        · exact hj
      · rintro ⟨hfe, hfH, hnot⟩
        refine ⟨hfH, fun ⟨j, hj⟩ => ?_⟩
        split_ifs at hj with hji
        · rcases Finset.mem_insert.mp hj with rfl | hM'
          · exact hfe rfl
          · exact hnot ⟨i, hM'⟩
        · exact hnot ⟨j, hj⟩
    have hd'_le : ∀ x : Fin 6, degRem H M' x ≤ d x := fun x => by
      dsimp only [degRem, d]; rw [hrem']; exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hd'_lt : degRem H M' u < d u := by
      dsimp only [degRem, d]; rw [hrem']
      have heq : (Erem.erase e).filter (fun f => u ∈ f) = (Erem.filter fun f => u ∈ f).erase e := by
        ext f; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hue⟩)]
      have : 0 < (Erem.filter fun f => u ∈ f).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hue⟩⟩
      dsimp only [Erem] at this ⊢; omega
    have hopt := hMopt M' hM'
    have h1' : ∑ x : Fin 6, (degRem H M' x - 2) ≤ ∑ x : Fin 6, (d x - 2) :=
      Finset.sum_le_sum fun x _ => by have := hd'_le x; omega
    have h2' : ∑ x : Fin 6, degRem H M' x * degRem H M' x ≤ ∑ x : Fin 6, d x * d x :=
      Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hd'_le x) (hd'_le x)
    have h3' : ∑ x : Fin 6, degRem H M' x < ∑ x : Fin 6, d x :=
      Finset.sum_lt_sum (fun x _ => hd'_le x) ⟨u, Finset.mem_univ u, hd'_lt⟩
    dsimp only [scoreM, d] at hopt h1' h2' h3'; omega
  -- 1-edge SWAP obstruction: if {v, u} ∈ Erem, i ∈ Free v, u ∉ S i, then u is matched in M i to some w with d w >= d v - 1!
  have hSwap : ∀ e ∈ Erem, ∀ v ∈ e, ∀ u ∈ e, v ≠ u → ∀ i ∈ Free v, u ∉ S i →
      ∃ f ∈ M i, u ∈ f ∧ ∃ w ∈ f, w ≠ u ∧ d v ≤ d w + 1 := by
    intro e he v hve u hue hvu i hi huS
    have heH : e ∈ H := (Finset.mem_sdiff.mp he).1
    have henotM : ∀ j, e ∉ M j := fun j hj => (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have he_eq : e = {v, u} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hue⟩)
      (by rw [Finset.card_pair hvu, hH2 e heH])).symm
    have hu_matched : ∃ f ∈ M i, u ∈ f := by
      by_contra hno; push Not at hno
      have hui : i ∈ Free u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, huS, hno⟩
      exact Finset.disjoint_left.mp (hFree_disj e he v hve u hue hvu) hi hui
    obtain ⟨f, hfMi, huf⟩ := hu_matched
    have hf2 : f.card = 2 := hH2 f (hM.1 i hfMi)
    obtain ⟨w, hwf, hwu⟩ : ∃ w ∈ f, w ≠ u := by
      have : (f.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huf, hf2]; decide)
      obtain ⟨w, hw⟩ := this; exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
    have hf_eq : f = {u, w} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hwf⟩)
      (by rw [Finset.card_pair hwu.symm, hf2])).symm
    have hvf : v ∉ f := (Finset.mem_filter.mp hi).2.2 f hfMi
    have hvw : v ≠ w := fun h => hvf (h ▸ hwf)
    refine ⟨f, hfMi, huf, w, hwf, hwu, ?_⟩
    by_contra hlt
    have hdw_lt : d w + 2 ≤ d v := by omega
    -- Swap f out of M i and e into M i!
    let M' : Fin 4 → Finset (Finset (Fin 6)) := fun j => if j = i then insert e (M i |>.erase f) else M j
    have hM' : ValidFourM H S M' := by
      refine ⟨fun j => ?_, fun j g hg => ?_, fun j g1 hg1 g2 hg2 hne => ?_, fun j1 j2 hne => ?_⟩
      · dsimp only [M']; split_ifs
        · exact Finset.insert_subset heH ((Finset.erase_subset f (M i)).trans (hM.1 i))
        · exact hM.1 j
      · dsimp only [M'] at hg; split_ifs at hg with hj
        · rw [hj]; rcases Finset.mem_insert.mp hg with rfl | hgM
          · rw [he_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
            exact ⟨(Finset.mem_filter.mp hi).2.1, huS⟩
          · exact hM.2.1 i g (Finset.mem_erase.mp hgM).2
        · exact hM.2.1 j g hg
      · dsimp only [M'] at hg1 hg2; split_ifs at hg1 hg2 with hj
        · rcases Finset.mem_insert.mp hg1 with rfl | h1 <;> rcases Finset.mem_insert.mp hg2 with rfl | h2
          · exact (hne rfl).elim
          · have h2m := (Finset.mem_erase.mp h2).2
            rw [he_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
            refine ⟨(Finset.mem_filter.mp hi).2.2 g2 h2m, fun hug2 => ?_⟩
            exact Finset.disjoint_left.mp (hM.2.2.1 i f hfMi g2 h2m (Finset.mem_erase.mp h2).1.symm) huf hug2
          · have h1m := (Finset.mem_erase.mp h1).2
            rw [he_eq, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
            refine ⟨(Finset.mem_filter.mp hi).2.2 g1 h1m, fun hug1 => ?_⟩
            exact Finset.disjoint_left.mp (hM.2.2.1 i f hfMi g1 h1m (Finset.mem_erase.mp h1).1.symm) huf hug1
          · exact hM.2.2.1 i g1 (Finset.mem_erase.mp h1).2 g2 (Finset.mem_erase.mp h2).2 hne
        · exact hM.2.2.1 j g1 hg1 g2 hg2 hne
      · dsimp only [M']
        by_cases hj1 : j1 = i <;> by_cases hj2 : j2 = i
        · exact (hne (hj1.trans hj2.symm)).elim
        · rw [if_pos hj1, if_neg hj2]; exact Finset.disjoint_insert_left.mpr ⟨henotM j2, (hM.2.2.2 i j2 (hj1 ▸ hne)).mono_left (Finset.erase_subset _ _)⟩
        · rw [if_neg hj1, if_pos hj2]; exact Finset.disjoint_insert_right.mpr ⟨henotM j1, (hM.2.2.2 j1 i (hj2 ▸ hne)).mono_right (Finset.erase_subset _ _)⟩
        · rw [if_neg hj1, if_neg hj2]; exact hM.2.2.2 j1 j2 hne
    have hrem' : remEdges H M' = insert f (Erem.erase e) := by
      ext g; simp only [remEdges, Erem, M', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hgH, hnot⟩
        by_cases hgf : g = f
        · exact Or.inl hgf
        · right; refine ⟨fun hge => hnot ⟨i, by simp [hge]⟩, hgH, fun ⟨j, hj⟩ => hnot ⟨j, ?_⟩⟩
          split_ifs with hji
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hji ▸ hj⟩)
          · exact hj
      · rintro (rfl | ⟨hge, hgH, hnot⟩)
        · refine ⟨hM.1 i hfMi, fun ⟨j, hj⟩ => ?_⟩
          split_ifs at hj with hji
          · rcases Finset.mem_insert.mp hj with hfe | hfer
            · exact henotM i (hfe ▸ hfMi)
            · exact (Finset.mem_erase.mp hfer).1 rfl
          · exact Finset.disjoint_left.mp (hM.2.2.2 i j (Ne.symm hji)) hfMi hj
        · refine ⟨hgH, fun ⟨j, hj⟩ => ?_⟩
          split_ifs at hj with hji
          · rcases Finset.mem_insert.mp hj with rfl | hfer
            · exact hge rfl
            · exact hnot ⟨i, (Finset.mem_erase.mp hfer).2⟩
          · exact hnot ⟨j, hj⟩
    have hf_notE : f ∉ Erem := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hfMi⟩)
    have hdv' : degRem H M' v = d v - 1 := by
      dsimp only [degRem, d]; rw [hrem']
      have heq : (insert f (Erem.erase e)).filter (fun g => v ∈ g) = (Erem.filter fun g => v ∈ g).erase e := by
        ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hv⟩
          · exact (hvf hv).elim
          · exact ⟨h1, h2, hv⟩
        · rintro ⟨h1, h2, hv⟩; exact ⟨Or.inr ⟨h1, h2⟩, hv⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hve⟩)]
    have hdw' : degRem H M' w = d w + 1 := by
      dsimp only [degRem, d]; rw [hrem']
      have hwe : w ∉ e := by rw [he_eq]; simp [hvw.symm, hwu]
      have heq : (insert f (Erem.erase e)).filter (fun g => w ∈ g) = insert f (Erem.filter fun g => w ∈ g) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, h2⟩, hw⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, hw⟩
        · rintro (rfl | ⟨h2, hw⟩)
          · exact ⟨Or.inl rfl, hwf⟩
          · exact ⟨Or.inr ⟨fun hge => hwe (hge ▸ hw), h2⟩, hw⟩
      rw [heq, Finset.card_insert_of_notMem (fun h => hf_notE (Finset.mem_filter.mp h).1)]
    have hd_other : ∀ x : Fin 6, x ≠ v → x ≠ w → degRem H M' x = d x := by
      intro x hxv hxw; dsimp only [degRem, d]; rw [hrem']
      by_cases hxu : x = u
      · rw [hxu]
        have heq1 : (insert f (Erem.erase e)).filter (fun g => u ∈ g) = insert f ((Erem.filter fun g => u ∈ g).erase e) := by
          ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, h2⟩, hu⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2, hu⟩
          · rintro (rfl | ⟨h1, h2, hu⟩)
            · exact ⟨Or.inl rfl, huf⟩
            · exact ⟨Or.inr ⟨h1, h2⟩, hu⟩
        rw [heq1, Finset.card_insert_of_notMem (fun h => hf_notE (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1),
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hue⟩)]
        have : 1 ≤ (Erem.filter fun g => u ∈ g).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hue⟩⟩
        dsimp only [Erem] at this ⊢; omega
      · have hxe : x ∉ e := by rw [he_eq]; simp [hxv, hxu]
        have hxf : x ∉ f := by rw [hf_eq]; simp [hxu, hxw]
        congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, h2⟩, hx⟩
          · exact (hxf hx).elim
          · exact ⟨h2, hx⟩
        · rintro ⟨h2, hx⟩; exact ⟨Or.inr ⟨fun hge => hxe (hge ▸ hx), h2⟩, hx⟩
    -- Compare scoreM H M' < scoreM H M using only v and w!
    have hsplit_sum : ∀ g : Fin 6 → ℕ, ∑ x : Fin 6, g x = g v + g w + ∑ x ∈ (Finset.univ.erase v).erase w, g x := by
      intro g
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v),
          ← Finset.add_sum_erase (Finset.univ.erase v) g (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)]
      omega
    have hopt := hMopt M' hM'
    dsimp only [scoreM] at hopt
    have h1 := hsplit_sum (fun x => degRem H M' x - 2)
    have h1o := hsplit_sum (fun x => d x - 2)
    have h2 := hsplit_sum (fun x => degRem H M' x * degRem H M' x)
    have h2o := hsplit_sum (fun x => d x * d x)
    have h3 := hsplit_sum (fun x => degRem H M' x)
    have h3o := hsplit_sum (fun x => d x)
    have hrem1 : ∑ x ∈ (Finset.univ.erase v).erase w, (degRem H M' x - 2) =
        ∑ x ∈ (Finset.univ.erase v).erase w, (d x - 2) :=
      Finset.sum_congr rfl fun x hx => by rw [hd_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]
    have hrem2 : ∑ x ∈ (Finset.univ.erase v).erase w, degRem H M' x * degRem H M' x =
        ∑ x ∈ (Finset.univ.erase v).erase w, d x * d x :=
      Finset.sum_congr rfl fun x hx => by rw [hd_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]
    have hrem3 : ∑ x ∈ (Finset.univ.erase v).erase w, degRem H M' x =
        ∑ x ∈ (Finset.univ.erase v).erase w, d x :=
      Finset.sum_congr rfl fun x hx => hd_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
    rw [h1, h1o, h2, h2o, h3, h3o, hrem1, hrem2, hrem3, hdv', hdw'] at hopt
    -- Note: since d w + 2 <= d v:
    --   (d v - 1 - 2) + (d w + 1 - 2) <= (d v - 2) + (d w - 2)
    --   (d v - 1)^2 + (d w + 1)^2 < (d v)^2 + (d w)^2  (strictly less by 2*(d v - d w - 1) >= 2!)
    --   (d v - 1) + (d w + 1) = d v + d w
    have hsq_lt : (d v - 1) * (d v - 1) + (d w + 1) * (d w + 1) < d v * d v + d w * d w := by
      have : 1 ≤ d v := by omega
      zify [this]
      nlinarith
    have hlin_le : (d v - 1 - 2) + (d w + 1 - 2) ≤ (d v - 2) + (d w - 2) := by omega
    have hsum_eq : (d v - 1) + (d w + 1) = d v + d w := by omega
    omega
  -- Helper: neighborhood of v in Erem has card = d v!
  let Nrem : Fin 6 → Finset (Fin 6) := fun v => (Erem.filter fun e => v ∈ e).biUnion fun e => e.erase v
  have hNrem_mem : ∀ v u : Fin 6, u ∈ Nrem v ↔ u ≠ v ∧ ({v, u} : Finset (Fin 6)) ∈ Erem := by
    intro v u; simp only [Nrem, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨e, ⟨he, hve⟩, huv, hue⟩
      have heq : ({v, u} : Finset (Fin 6)) = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hue⟩)
        (by rw [Finset.card_pair huv.symm, hH2 e (Finset.mem_sdiff.mp he).1])
      exact ⟨huv, heq.symm ▸ he⟩
    · rintro ⟨huv, he⟩
      exact ⟨{v, u}, ⟨he, Finset.mem_insert_self _ _⟩, huv, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hNrem_card : ∀ v : Fin 6, (Nrem v).card = d v := by
    intro v
    have hpw : ((Erem.filter fun e => v ∈ e) : Set (Finset (Fin 6))).PairwiseDisjoint (fun e => e.erase v) := by
      intro e1 h1 e2 h2 hne; change Disjoint (e1.erase v) (e2.erase v)
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have huv := (Finset.mem_erase.mp hu1).1
      have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
      have he1 : ({u, v} : Finset (Fin 6)) = e1 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hu1).2, Finset.singleton_subset_iff.mpr h1'.2⟩)
        (by rw [Finset.card_pair huv, hH2 e1 (Finset.mem_sdiff.mp h1'.1).1])
      have he2 : ({u, v} : Finset (Fin 6)) = e2 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hu2).2, Finset.singleton_subset_iff.mpr h2'.2⟩)
        (by rw [Finset.card_pair huv, hH2 e2 (Finset.mem_sdiff.mp h2'.1).1])
      exact hne (he1.symm.trans he2)
    rw [Finset.card_biUnion hpw]
    calc ∑ e ∈ Erem.filter (fun e => v ∈ e), (e.erase v).card = ∑ _e ∈ Erem.filter (fun e => v ∈ e), 1 :=
          Finset.sum_congr rfl fun e he => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, hH2 e (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1]
      _ = d v := by simp [d, degRem, Erem]
  -- Helper: from hSwap, for any v and i in Free v, Nrem v \ S i maps injectively into {w != v : w not in S i and d v <= d w + 1}!
  have hSwap_bound : ∀ v : Fin 6, ∀ i ∈ Free v,
      ((Nrem v) \ S i).card ≤
      ((Finset.univ.erase v).filter fun w => w ∉ S i ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i, w ∈ f).card := by
    intro v i hi
    have hstep : ∀ u ∈ (Nrem v) \ S i, ∃ w : Fin 6, w ≠ v ∧ w ∉ S i ∧ d v ≤ d w + 1 ∧
        ∃ f ∈ M i, u ∈ f ∧ w ∈ f ∧ w ≠ u := by
      intro u hu
      have huN := (Finset.mem_sdiff.mp hu).1; have huS := (Finset.mem_sdiff.mp hu).2
      obtain ⟨huv, he⟩ := (hNrem_mem v u).mp huN
      obtain ⟨f, hfMi, huf, w, hwf, hwu, hdw⟩ := hSwap {v, u} he v (by simp) u (by simp) huv.symm i hi huS
      have hvf : v ∉ f := (Finset.mem_filter.mp hi).2.2 f hfMi
      have hvw : w ≠ v := fun h => hvf (h ▸ hwf)
      have hwS : w ∉ S i := Finset.disjoint_left.mp (hM.2.1 i f hfMi) hwf
      exact ⟨w, hvw, hwS, hdw, f, hfMi, huf, hwf, hwu⟩
    let T := (Finset.univ.erase v).filter fun w => w ∉ S i ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i, w ∈ f
    let U : Finset (Fin 6) := (Nrem v) \ S i
    let ψ : U → Fin 6 := fun u => (hstep u.1 u.2).choose
    have hψ_mem : ∀ u : U, ψ u ∈ T := fun u => by
      have hs := (hstep u.1 u.2).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs.1, Finset.mem_univ _⟩, hs.2.1, hs.2.2.1,
        hs.2.2.2.choose, hs.2.2.2.choose_spec.1, hs.2.2.2.choose_spec.2.2.1⟩
    have hψ_inj : Function.Injective ψ := by
      intro u1 u2 heq; by_contra hne
      have hs1 := (hstep u1.1 u1.2).choose_spec.2.2.2
      have hs2 := (hstep u2.1 u2.2).choose_spec.2.2.2
      set f1 := hs1.choose; set f2 := hs2.choose
      have hf12 : f1 = f2 := by
        by_contra hnf
        have h1m : ψ u1 ∈ f1 := hs1.choose_spec.2.2.1
        have h2m : ψ u2 ∈ f2 := hs2.choose_spec.2.2.1
        exact Finset.disjoint_left.mp (hM.2.2.1 i f1 hs1.choose_spec.1 f2 hs2.choose_spec.1 hnf)
          h1m (heq ▸ h2m)
      -- u1, u2, ψ u1 are 3 vertices in f1 (card 2)!
      have hu1w : u1.1 ≠ ψ u1 := hs1.choose_spec.2.2.2.symm
      have hu2w : u2.1 ≠ ψ u1 := heq ▸ hs2.choose_spec.2.2.2.symm
      have hu12 : u1.1 ≠ u2.1 := fun h => hne (Subtype.ext h)
      have hsub : ({u1.1, u2.1, ψ u1} : Finset (Fin 6)) ⊆ f1 :=
        Finset.insert_subset_iff.mpr ⟨hs1.choose_spec.2.1,
          Finset.insert_subset_iff.mpr ⟨hf12 ▸ hs2.choose_spec.2.1, Finset.singleton_subset_iff.mpr hs1.choose_spec.2.2.1⟩⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu1w]), Finset.card_pair hu2w, hH2 f1 (hM.1 i hs1.choose_spec.1)] at h3
      omega
    calc ((Nrem v) \ S i).card = (Finset.univ.image ψ).card := by
          rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_coe]
      _ ≤ T.card := Finset.card_le_card fun w hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact hψ_mem u
  -- Also parity bound: in M i, matched vertices form pairs inside Fin 6 \ ({v} ∪ S i), so matched count is even!
  have hMatched_even : ∀ v : Fin 6, ∀ i ∈ Free v,
      ((Nrem v) \ S i).card ≤ 2 * ((5 - (S i).card) / 2) := by
    intro v i hi
    have hvS : v ∉ S i := (Finset.mem_filter.mp hi).2.1
    have hsub : (Nrem v) \ S i ⊆ (M i).biUnion id := by
      intro u hu
      obtain ⟨huv, he⟩ := (hNrem_mem v u).mp (Finset.mem_sdiff.mp hu).1
      obtain ⟨f, hfMi, huf, _⟩ := hSwap {v, u} he v (by simp) u (by simp) huv.symm i hi (Finset.mem_sdiff.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨f, hfMi, huf⟩
    have hpw : (M i : Set (Finset (Fin 6))).PairwiseDisjoint id := fun e1 h1 e2 h2 hne => hM.2.2.1 i e1 h1 e2 h2 hne
    have hbi_eq : ((M i).biUnion id).card = 2 * (M i).card := by
      rw [Finset.card_biUnion hpw]
      calc ∑ f ∈ M i, f.card = ∑ _f ∈ M i, 2 := Finset.sum_congr rfl fun f hf => hH2 f (hM.1 i hf)
        _ = 2 * (M i).card := by simp [mul_comm]
    have hbi_sub : (M i).biUnion id ⊆ (Finset.univ.erase v) \ S i := by
      intro x hx; obtain ⟨f, hfMi, hxf⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun hxv => (Finset.mem_filter.mp hi).2.2 f hfMi (hxv ▸ hxf), Finset.mem_univ x⟩,
        Finset.disjoint_left.mp (hM.2.1 i f hfMi) hxf⟩
    have hbi_le : ((M i).biUnion id).card ≤ 5 - (S i).card := by
      have h1 := Finset.card_le_card hbi_sub
      have hSi_sub : S i ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hx), Finset.mem_univ x⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSi_sub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hle1 := Finset.card_le_card hsub
    omega
  -- CLAIM A1: No vertex v with ¬ isSingleV v has d v >= 4!
  have hd_le3_non1 : ∀ v : Fin 6, ¬ isSingleV v → d v ≤ 3 := by
    intro v hns; by_contra hgt
    have hdv4 : 4 ≤ d v := by omega
    have hFree3 : 3 ≤ (Free v).card := by have := (hFree_ge v).1 hns; omega
    -- Every u in Nrem v has Free u ⊆ Finset.univ \ Free v (card <= 1), so if ¬ isSingleV u then d u <= 2!
    have hN_le2 : ∀ u ∈ Nrem v, ¬ isSingleV u → d u ≤ 2 := by
      intro u hu hnsu
      obtain ⟨huv, he⟩ := (hNrem_mem v u).mp hu
      have hdisj := hFree_disj {v, u} he v (by simp) u (by simp) huv.symm
      have hsum : (Free v).card + (Free u).card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_univ _).trans (by simp)
      have := (hFree_ge u).1 hnsu; omega
    -- Also d v <= 4 because v ∈ some S i0 with |S i0| >= 2 -> deg_H(v) <= 4!
    have hdv_eq4 : d v = 4 := by
      obtain ⟨i0, hi0⟩ := hcov v
      have hne1 : (S i0).card ≠ 1 := fun hc1 => by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
        exact hns ⟨i0, (Finset.mem_singleton.mp (hx ▸ hi0)) ▸ hx⟩
      have hge1 : 1 ≤ (S i0).card - 1 := by have := Finset.card_pos.mpr ⟨v, hi0⟩; omega
      have hsum := hdegH_le v
      have h1 := Finset.single_le_sum (s := Finset.univ.filter fun i : Fin 4 => v ∈ S i)
        (f := fun i : Fin 4 => (S i).card - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩)
      have hsp := hdeg_split v
      omega
    -- Unique z outside {v} ∪ Nrem v:
    have hcompl1 : ((Finset.univ.erase v) \ Nrem v).card = 1 := by
      have hsub : Nrem v ⊆ Finset.univ.erase v := fun u hu => Finset.mem_erase.mpr ⟨((hNrem_mem v u).mp hu).1, Finset.mem_univ u⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hNrem_card v, hdv_eq4]
    obtain ⟨z, hzeq⟩ := Finset.card_eq_one.mp hcompl1
    by_cases hex1 : ∃ w0 : Fin 6, isSingleV w0
    · obtain ⟨w0, i1, hi1⟩ := hex1
      -- Since ¬ isSingleV v, v ≠ w0 so v ∉ S i1! And v is matched in ZERO colors (since d v = 4 and deg_H(v) <= 4),
      -- so i1 ∈ Free v!
      have hvw0 : v ≠ w0 := fun h => hns ⟨i1, h ▸ hi1⟩
      have hv_notSi1 : v ∉ S i1 := by rw [hi1]; simp [hvw0]
      have hmatch0 : (Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e).card = 0 := by
        obtain ⟨i0, hi0⟩ := hcov v
        have hne1 : (S i0).card ≠ 1 := fun hc1 => by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
          exact hns ⟨i0, (Finset.mem_singleton.mp (hx ▸ hi0)) ▸ hx⟩
        have hge1 : 1 ≤ (S i0).card - 1 := by have := Finset.card_pos.mpr ⟨v, hi0⟩; omega
        have hsum := hdegH_le v; have hsp := hdeg_split v
        have h1 := Finset.single_le_sum (s := Finset.univ.filter fun i : Fin 4 => v ∈ S i)
          (f := fun i : Fin 4 => (S i).card - 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩)
        omega
      have hi1_free : i1 ∈ Free v := Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hv_notSi1, fun e he hve => by
        have : 1 ≤ (Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e).card :=
          Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩⟩
        omega⟩
      -- Apply hSwap_bound at i1: ((Nrem v) \ S i1).card >= 4 - 1 = 3, while targets must be in {w != v : w not in {w0} and d w >= 3} ⊆ {z} (size <= 1)!
      have hsb := hSwap_bound v i1 hi1_free
      have hT_sub : (Finset.univ.erase v).filter (fun w => w ∉ S i1 ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i1, w ∈ f) ⊆ {z} := by
        intro w hw; rw [Finset.mem_singleton]
        have hw' := Finset.mem_filter.mp hw
        have hww0 : w ≠ w0 := fun h => hw'.2.1 (by rw [hi1, h]; simp)
        have hns_w : ¬ isSingleV w := fun h => hww0 (hSingle_uniq w w0 h ⟨i1, hi1⟩)
        have hwnotN : w ∉ Nrem v := fun hN => by have := hN_le2 w hN hns_w; omega
        exact Finset.mem_singleton.mp (hzeq ▸ Finset.mem_sdiff.mpr ⟨hw'.1, hwnotN⟩)
      have hle1 : ((Nrem v) \ S i1).card ≤ 1 := hsb.trans ((Finset.card_le_card hT_sub).trans (by simp))
      have hge3 : 3 ≤ ((Nrem v) \ S i1).card := by
        have := Finset.card_sdiff_add_card_inter (Nrem v) (S i1)
        have h1' : (Nrem v ∩ S i1).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hi1]; simp)
        rw [hNrem_card v, hdv_eq4] at this; omega
      omega
    · -- NO size-1 set exists! So EVERY w in Nrem v has d w <= 2!
      -- Thus for every i in Free v (at least 3 colors!), targets ⊆ {z} (size <= 1), so |Nrem v ∩ S i| >= 3!
      -- Pick 2 distinct i1, i2 in Free v: |S i1 ∩ S i2| >= 3 + 3 - 4 = 2 > 1, contradiction!
      obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Free v).card)
      have hcap3 : ∀ i ∈ Free v, 3 ≤ (Nrem v ∩ S i).card := by
        intro i hi
        have hsb := hSwap_bound v i hi
        have hT_sub : (Finset.univ.erase v).filter (fun w => w ∉ S i ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i, w ∈ f) ⊆ {z} := by
          intro w hw; rw [Finset.mem_singleton]
          have hw' := Finset.mem_filter.mp hw
          have hns_w : ¬ isSingleV w := fun h => hex1 ⟨w, h⟩
          have hwnotN : w ∉ Nrem v := fun hN => by have := hN_le2 w hN hns_w; omega
          exact Finset.mem_singleton.mp (hzeq ▸ Finset.mem_sdiff.mpr ⟨hw'.1, hwnotN⟩)
        have hle1 : ((Nrem v) \ S i).card ≤ 1 := hsb.trans ((Finset.card_le_card hT_sub).trans (by simp))
        have := Finset.card_sdiff_add_card_inter (Nrem v) (S i)
        rw [hNrem_card v, hdv_eq4] at this; omega
      have h1' := hcap3 i1 hi1; have h2' := hcap3 i2 hi2
      have hu := Finset.card_union_add_card_inter (Nrem v ∩ S i1) (Nrem v ∩ S i2)
      have hu_le4 : ((Nrem v ∩ S i1) ∪ (Nrem v ∩ S i2)).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans (by rw [hNrem_card v, hdv_eq4])
      have hi_le1 : ((Nrem v ∩ S i1) ∩ (Nrem v ∩ S i2)).card ≤ 1 :=
        (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩).trans (hlin i1 i2 hi12)
      omega
  -- CLAIM A2: Every vertex v (including w0!) has d v <= 3!
  have hd_le3 : ∀ v : Fin 6, d v ≤ 3 := by
    intro v
    by_cases hns : ¬ isSingleV v
    · exact hd_le3_non1 v hns
    · push Not at hns
      obtain ⟨i3, hi3⟩ := hns
      by_contra hgt
      have hdv4 : 4 ≤ d v := by omega
      have hFree2 : 2 ≤ (Free v).card := by have := (hFree_ge v).2; omega
      have hdv_le5 : d v ≤ 5 := by have := hdegH_le v; have := hdeg_split v; omega
      by_cases hdv5 : d v = 5
      · -- d v = 5: v is in NO other S i (so Free v has size 3 = univ.erase i3),
        -- Nrem v = univ.erase v, and for each i in Free v, parity bound forces |S i| = 3 (since |S i| != 1 and 5 - |S i| even)!
        have hFree3 : 3 ≤ (Free v).card := by
          have := (hFree_ge v).2; omega
        have hFreed : Free v = Finset.univ.erase i3 := Finset.eq_of_subset_of_card_le
          (fun i hi => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hi).2.1 (by rw [h, hi3]; simp), Finset.mem_univ i⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ i3), Finset.card_univ, Fintype.card_fin]; exact hFree3)
        -- All 3 sets S i (i != i3) are subsets of univ.erase v (size 5) of card 3 -> impossible by linearity!
        have hSi3 : ∀ i : Fin 4, i ≠ i3 → (S i).card = 3 ∧ v ∉ S i := by
          intro i hi
          have hif : i ∈ Free v := by rw [hFreed]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hvnot : v ∉ S i := (Finset.mem_filter.mp hif).2.1
          have hNeq : Nrem v = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
            (fun u hu => Finset.mem_erase.mpr ⟨((hNrem_mem v u).mp hu).1, Finset.mem_univ u⟩)
            (by rw [hNrem_card v, hdv5, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
          have hSsub : S i ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), Finset.mem_univ x⟩
          have hdiff : ((Nrem v) \ S i).card = 5 - (S i).card := by
            rw [hNeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          have hpe := hMatched_even v i hif
          rw [hdiff] at hpe
          have hne1 : (S i).card ≠ 1 := fun hc1 => by
            have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => (S k).card = 1).card :=
              (Finset.card_pair hi).symm ▸ Finset.card_le_card
                (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc1⟩,
                  Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i3, by rw [hi3]; simp⟩)⟩)
            omega
          have hle5 : (S i).card ≤ 5 := (Finset.card_le_card hSsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; simp)
          -- Also |S i| != 5 (since i1, i2 would overlap in >= 5 + 3 - 5 = 3 > 1!). Actually check |S i| >= 3!
          by_cases hc5 : (S i).card = 5
          · -- Pick another j != i, i3: |S j| >= 3 and S i = univ.erase v -> |S i ∩ S j| = |S j| >= 3 > 1!
            have hrem2 : ((Finset.univ.erase i3).erase i).Nonempty := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ i3), Finset.card_univ, Fintype.card_fin]; decide)
            obtain ⟨j, hj⟩ := hrem2
            have hj1 := (Finset.mem_erase.mp hj).1; have hj3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hjf : j ∈ Free v := by rw [hFreed]; exact Finset.mem_erase.mpr ⟨hj3, Finset.mem_univ j⟩
            have hSj_sub : S j ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hjf).2.1 (h ▸ hx), Finset.mem_univ x⟩
            have hSi_eq : S i = Finset.univ.erase v := Finset.eq_of_subset_of_card_le hSsub (by rw [hc5, Finset.card_erase_of_mem (Finset.mem_univ v)]; simp)
            have hSj_c : (S j).card ≤ 1 := by
              have := hlin i j hj1.symm; rw [hSi_eq, Finset.inter_eq_right.mpr hSj_sub] at this; exact this
            have hpej := hMatched_even v j hjf
            have hdiffj : ((Nrem v) \ S j).card = 5 - (S j).card := by
              rw [hNeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hSj_sub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            rw [hdiffj] at hpej
            have hjne1 : (S j).card ≠ 1 := fun h1' => by
              have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => (S k).card = 1).card :=
                (Finset.card_pair hj3).symm ▸ Finset.card_le_card
                  (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1'⟩,
                    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i3, by rw [hi3]; simp⟩)⟩)
              omega
            omega
          · exact ⟨by omega, hvnot⟩
        -- 3 linear triples inside 5 points univ.erase v: sum of cards = 9 > 5 + 3 = 8!
        -- Explicitly: |S j1 ∪ S j2| = 3 + 3 - |S j1 ∩ S j2| >= 5, so S j1 ∪ S j2 = univ.erase v,
        -- then S j3 (size 3) hits S j1 in <= 1 and S j2 in <= 1 -> |S j3| <= 2 < 3!
        obtain ⟨j1, j2, j3, hj12, hj13, hj23, heq3⟩ := Finset.card_eq_three.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ i3), Finset.card_univ, Fintype.card_fin] : (Finset.univ.erase i3).card = 3)
        have h13 : j1 ≠ i3 := (Finset.mem_erase.mp (heq3 ▸ Finset.mem_insert_self j1 _)).1
        have h23 : j2 ≠ i3 := (Finset.mem_erase.mp (heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j2 _))).1
        have h33 : j3 ≠ i3 := (Finset.mem_erase.mp (heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self j3)))).1
        have hs1 := hSi3 j1 h13; have hs2 := hSi3 j2 h23; have hs3 := hSi3 j3 h33
        have hu12 : (S j1 ∪ S j2).card = 5 := by
          have h1' := Finset.card_union_add_card_inter (S j1) (S j2)
          have hsub : S j1 ∪ S j2 ⊆ Finset.univ.erase v := Finset.union_subset
            (fun x hx => Finset.mem_erase.mpr ⟨fun h => hs1.2 (h ▸ hx), Finset.mem_univ x⟩)
            (fun x hx => Finset.mem_erase.mpr ⟨fun h => hs2.2 (h ▸ hx), Finset.mem_univ x⟩)
          have hle5 : (S j1 ∪ S j2).card ≤ 5 :=
            (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
          have := hlin j1 j2 hj12; omega
        have hu_eq : S j1 ∪ S j2 = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
          (Finset.union_subset
            (fun x hx => Finset.mem_erase.mpr ⟨fun h => hs1.2 (h ▸ hx), Finset.mem_univ x⟩)
            (fun x hx => Finset.mem_erase.mpr ⟨fun h => hs2.2 (h ▸ hx), Finset.mem_univ x⟩))
          (by rw [hu12, Finset.card_erase_of_mem (Finset.mem_univ v)]; simp)
        have h3sub : S j3 ⊆ (S j3 ∩ S j1) ∪ (S j3 ∩ S j2) := by
          intro x hx
          have hx5 : x ∈ S j1 ∪ S j2 := hu_eq.symm ▸ Finset.mem_erase.mpr ⟨fun h => hs3.2 (h ▸ hx), Finset.mem_univ x⟩
          rcases Finset.mem_union.mp hx5 with h1' | h2'
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h1'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h2'⟩)
        have hle2 := (Finset.card_le_card h3sub).trans (Finset.card_union_le _ _)
        have := hlin j3 j1 hj13.symm; have := hlin j3 j2 hj23.symm; omega
      · -- d v = 4! Apply our exact 4-tuple kill!
        have hdv_eq4 : d v = 4 := by omega
        obtain ⟨i1, hi1f, i2, hi2f, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Free v).card)
        have hi13 : i1 ≠ i3 := fun h => (Finset.mem_filter.mp hi1f).2.1 (by rw [h, hi3]; simp)
        have hi23 : i2 ≠ i3 := fun h => (Finset.mem_filter.mp hi2f).2.1 (by rw [h, hi3]; simp)
        -- Unique 4th index i0 distinct from i1, i2, i3:
        have hi0_ex : (((Finset.univ.erase i3).erase i1).erase i2).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_erase.mpr ⟨hi23, Finset.mem_univ i2⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi13, Finset.mem_univ i1⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i3), Finset.card_univ, Fintype.card_fin]
        obtain ⟨i0, hi0eq⟩ := Finset.card_eq_one.mp hi0_ex
        have hi0m : i0 ∈ ((Finset.univ.erase i3).erase i1).erase i2 := by rw [hi0eq]; simp
        have hi02 : i0 ≠ i2 := (Finset.mem_erase.mp hi0m).1
        have hi01 : i0 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi0m).2).1
        have hi03 : i0 ≠ i3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi0m).2).2).1
        -- Unique z outside {v} ∪ Nrem v:
        have hcompl1 : ((Finset.univ.erase v) \ Nrem v).card = 1 := by
          have hsub : Nrem v ⊆ Finset.univ.erase v := fun u hu => Finset.mem_erase.mpr ⟨((hNrem_mem v u).mp hu).1, Finset.mem_univ u⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hNrem_card v, hdv_eq4]
        obtain ⟨z, hzeq⟩ := Finset.card_eq_one.mp hcompl1
        -- Every u in Nrem v with d u = 3 has u != v, so |Free u| >= 2, Free u ⊆ {i0, i3} -> Free u = {i0, i3}!
        let D3N := (Nrem v).filter fun u => d u = 3
        have hD3N_free : ∀ u ∈ D3N, Free u = {i0, i3} := by
          intro u hu
          have huN := (Finset.mem_filter.mp hu).1; have hdu3 := (Finset.mem_filter.mp hu).2
          obtain ⟨huv, he⟩ := (hNrem_mem v u).mp huN
          have hns_u : ¬ isSingleV u := fun h => huv (hSingle_uniq u v h ⟨i3, hi3⟩)
          have hfu2 : 2 ≤ (Free u).card := by have := (hFree_ge u).1 hns_u; omega
          have hdisj := hFree_disj {v, u} he v (by simp) u (by simp) huv.symm
          have hsub : Free u ⊆ {i0, i3} := by
            intro j hj
            have h1 : j ≠ i1 := fun h => Finset.disjoint_left.mp hdisj hi1f (h ▸ hj)
            have h2 : j ≠ i2 := fun h => Finset.disjoint_left.mp hdisj hi2f (h ▸ hj)
            by_cases h3 : j = i3
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h3)
            · have hjm : j ∈ ((Finset.univ.erase i3).erase i1).erase i2 :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h3, Finset.mem_univ j⟩⟩⟩
              rw [hi0eq, Finset.mem_singleton] at hjm
              exact Finset.mem_insert.mpr (Or.inl hjm)
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hi03]; exact hfu2)
        -- Every u in D3N is in S i1 ∪ S i2 (since u ∉ S i0 and u ∉ S i3)!
        have hD3N_in12 : ∀ u ∈ D3N, u ∈ S i1 ∪ S i2 := by
          intro u hu
          have hfu := hD3N_free u hu
          have hnot0 : u ∉ S i0 := (Finset.mem_filter.mp (hfu ▸ Finset.mem_insert_self i0 {i3})).2.1
          have hnot3 : u ∉ S i3 := (Finset.mem_filter.mp (hfu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i3))).2.1
          obtain ⟨j, hj⟩ := hcov u
          have hj_ne0 : j ≠ i0 := fun h => hnot0 (h ▸ hj)
          have hj_ne3 : j ≠ i3 := fun h => hnot3 (h ▸ hj)
          by_cases hj1 : j = i1
          · exact Finset.mem_union_left _ (hj1 ▸ hj)
          · by_cases hj2 : j = i2
            · exact Finset.mem_union_right _ (hj2 ▸ hj)
            · exfalso
              have : j ∈ ((Finset.univ.erase i3).erase i1).erase i2 :=
                Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj_ne3, Finset.mem_univ j⟩⟩⟩
              rw [hi0eq, Finset.mem_singleton] at this; exact hj_ne0 this
        -- If any u ∈ D3N ∩ S i1 is matched in M i2, then deg_H(u) >= 4 -> |S i1| <= 2!
        have hS1_le2_of_used : (∃ u ∈ D3N, u ∈ S i1 ∧ u ∉ S i2 ∧ ∃ f ∈ M i2, u ∈ f) → (S i1).card ≤ 2 := by
          rintro ⟨u, hu, huS1, _, f, hfM2, huf⟩
          have hsp := hdeg_split u
          have hdh := hdegH_le u
          have h1' : 1 ≤ (Finset.univ.filter fun j : Fin 4 => ∃ e ∈ M j, u ∈ e).card :=
            Finset.card_pos.mpr ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfM2, huf⟩⟩
          have h2' := Finset.single_le_sum (s := Finset.univ.filter fun j : Fin 4 => u ∈ S j)
            (f := fun j : Fin 4 => (S j).card - 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, huS1⟩)
          have hdu3 := (Finset.mem_filter.mp hu).2
          omega
        have hS2_le2_of_used : (∃ u ∈ D3N, u ∈ S i2 ∧ u ∉ S i1 ∧ ∃ f ∈ M i1, u ∈ f) → (S i2).card ≤ 2 := by
          rintro ⟨u, hu, huS2, _, f, hfM1, huf⟩
          have hsp := hdeg_split u
          have hdh := hdegH_le u
          have h1' : 1 ≤ (Finset.univ.filter fun j : Fin 4 => ∃ e ∈ M j, u ∈ e).card :=
            Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfM1, huf⟩⟩
          have h2' := Finset.single_le_sum (s := Finset.univ.filter fun j : Fin 4 => u ∈ S j)
            (f := fun j : Fin 4 => (S j).card - 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i2, huS2⟩)
          have hdu3 := (Finset.mem_filter.mp hu).2
          omega
        -- Set up target bounds T1 (for M i1) and T2 (for M i2)!
        let T1 := (Finset.univ.erase v).filter fun w => w ∉ S i1 ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i1, w ∈ f
        let T2 := (Finset.univ.erase v).filter fun w => w ∉ S i2 ∧ d v ≤ d w + 1 ∧ ∃ f ∈ M i2, w ∈ f
        let A1 := T2 ∩ (Nrem v)
        let A2 := T1 ∩ (Nrem v)
        have hT1_sub : T1 ⊆ A2 ∪ (if z ∈ T1 then {z} else ∅) := by
          intro w hw
          by_cases hwN : w ∈ Nrem v
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwN⟩)
          · have hwz : w = z := Finset.mem_singleton.mp (hzeq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwN⟩)
            subst hwz; exact Finset.mem_union_right _ (by simp [hw])
        have hT2_sub : T2 ⊆ A1 ∪ (if z ∈ T2 then {z} else ∅) := by
          intro w hw
          by_cases hwN : w ∈ Nrem v
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwN⟩)
          · have hwz : w = z := Finset.mem_singleton.mp (hzeq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwN⟩)
            subst hwz; exact Finset.mem_union_right _ (by simp [hw])
        have hA2_sub : A2 ⊆ (Nrem v ∩ S i2) \ S i1 := by
          intro w hw
          have hwT := Finset.mem_filter.mp (Finset.mem_inter.mp hw).1
          have hwN := (Finset.mem_inter.mp hw).2
          have hdw3 : d w = 3 := by
            have := hd_le3_non1 w (fun h => (Finset.mem_erase.mp hwT.1).1 (hSingle_uniq w v h ⟨i3, hi3⟩))
            omega
          have hwD : w ∈ D3N := Finset.mem_filter.mpr ⟨hwN, hdw3⟩
          have hw12 := hD3N_in12 w hwD
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwN, (Finset.mem_union.mp hw12).resolve_left hwT.2.1⟩, hwT.2.1⟩
        have hA1_sub : A1 ⊆ (Nrem v ∩ S i1) \ S i2 := by
          intro w hw
          have hwT := Finset.mem_filter.mp (Finset.mem_inter.mp hw).1
          have hwN := (Finset.mem_inter.mp hw).2
          have hdw3 : d w = 3 := by
            have := hd_le3_non1 w (fun h => (Finset.mem_erase.mp hwT.1).1 (hSingle_uniq w v h ⟨i3, hi3⟩))
            omega
          have hwD : w ∈ D3N := Finset.mem_filter.mpr ⟨hwN, hdw3⟩
          have hw12 := hD3N_in12 w hwD
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwN, (Finset.mem_union.mp hw12).resolve_right hwT.2.1⟩, hwT.2.1⟩
        have hsb1 : ((Nrem v) \ S i1).card ≤ T1.card := hSwap_bound v i1 hi1f
        have hsb2 : ((Nrem v) \ S i2).card ≤ T2.card := hSwap_bound v i2 hi2f
        set s1 := (Nrem v ∩ S i1).card
        set s2 := (Nrem v ∩ S i2).card
        set ov := (Nrem v ∩ S i1 ∩ S i2).card
        have hov_le1 : ov ≤ 1 := (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩).trans (hlin i1 i2 hi12)
        have hs12_sum : s1 + s2 ≤ 4 + ov := by
          have hu := Finset.card_union_add_card_inter (Nrem v ∩ S i1) (Nrem v ∩ S i2)
          have hle4 : ((Nrem v ∩ S i1) ∪ (Nrem v ∩ S i2)).card ≤ 4 :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans (by rw [hNrem_card v, hdv_eq4])
          have hi_eq : ((Nrem v ∩ S i1) ∩ (Nrem v ∩ S i2)) = Nrem v ∩ S i1 ∩ S i2 := by ext x; simp; tauto
          rw [hi_eq] at hu; omega
        have hA2_le : A2.card ≤ s2 - ov := by
          have h1' := Finset.card_le_card hA2_sub
          have h2' := Finset.card_sdiff_add_card_inter (Nrem v ∩ S i2) (S i1)
          have hi_eq : (Nrem v ∩ S i2) ∩ S i1 = Nrem v ∩ S i1 ∩ S i2 := by ext x; simp; tauto
          rw [hi_eq] at h2'; omega
        have hA1_le : A1.card ≤ s1 - ov := by
          have h1' := Finset.card_le_card hA1_sub
          have h2' := Finset.card_sdiff_add_card_inter (Nrem v ∩ S i1) (S i2)
          omega
        have hs1_A1 : A1.card > 0 → (S i1).card ≤ 2 := by
          intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          have huT := Finset.mem_filter.mp (Finset.mem_inter.mp hu).1
          have huN := (Finset.mem_inter.mp hu).2
          have hdu3 : d u = 3 := by
            have := hd_le3_non1 u (fun h => (Finset.mem_erase.mp huT.1).1 (hSingle_uniq u v h ⟨i3, hi3⟩)); omega
          have hu1 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hA1_sub hu)).1).2
          exact hS1_le2_of_used ⟨u, Finset.mem_filter.mpr ⟨huN, hdu3⟩, hu1, huT.2.1, huT.2.2.2⟩
        have hs2_A2 : A2.card > 0 → (S i2).card ≤ 2 := by
          intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          have huT := Finset.mem_filter.mp (Finset.mem_inter.mp hu).1
          have huN := (Finset.mem_inter.mp hu).2
          have hdu3 : d u = 3 := by
            have := hd_le3_non1 u (fun h => (Finset.mem_erase.mp huT.1).1 (hSingle_uniq u v h ⟨i3, hi3⟩)); omega
          have hu2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hA2_sub hu)).1).2
          exact hS2_le2_of_used ⟨u, Finset.mem_filter.mpr ⟨huN, hdu3⟩, hu2, huT.2.1, huT.2.2.2⟩
        have hs1_le_S1 : s1 ≤ (S i1).card := Finset.card_le_card Finset.inter_subset_right
        have hs2_le_S2 : s2 ≤ (S i2).card := Finset.card_le_card Finset.inter_subset_right
        have hdiff1 : 4 - s1 ≤ T1.card := by
          have := Finset.card_sdiff_add_card_inter (Nrem v) (S i1)
          rw [hNrem_card v, hdv_eq4] at this
          change ((Nrem v) \ S i1).card + s1 = 4 at this; omega
        have hdiff2 : 4 - s2 ≤ T2.card := by
          have := Finset.card_sdiff_add_card_inter (Nrem v) (S i2)
          rw [hNrem_card v, hdv_eq4] at this
          change ((Nrem v) \ S i2).card + s2 = 4 at this; omega
        set z1 := if z ∈ T1 then 1 else 0
        set z2 := if z ∈ T2 then 1 else 0
        have hT1_le : T1.card ≤ A2.card + z1 := by
          have := (Finset.card_le_card hT1_sub).trans (Finset.card_union_le _ _)
          dsimp only [z1]; split_ifs at this ⊢ <;> simp at this <;> omega
        have hT2_le : T2.card ≤ A1.card + z2 := by
          have := (Finset.card_le_card hT2_sub).trans (Finset.card_union_le _ _)
          dsimp only [z2]; split_ifs at this ⊢ <;> simp at this <;> omega
        -- Crucial: z CANNOT be in BOTH T1 and T2 (because then z ∉ S i1, S i2, S i3 -> z ∈ S i0 (|S i0| >= 2) -> deg_H(z) <= 4 < 3 + 2)!
        have hz_not_both : ¬ (z ∈ T1 ∧ z ∈ T2) := by
          rintro ⟨hzT1, hzT2⟩
          have h1' := Finset.mem_filter.mp hzT1; have h2' := Finset.mem_filter.mp hzT2
          have hzv : z ≠ v := (Finset.mem_erase.mp h1'.1).1
          have hz_not3 : z ∉ S i3 := by rw [hi3]; simp [hzv]
          have hdz3 : d z = 3 := by
            have := hd_le3_non1 z (fun h => hzv (hSingle_uniq z v h ⟨i3, hi3⟩)); omega
          obtain ⟨jz, hjz⟩ := hcov z
          have hjz0 : jz = i0 := by
            have hne1 : jz ≠ i1 := fun h => h1'.2.1 (h ▸ hjz)
            have hne2 : jz ≠ i2 := fun h => h2'.2.1 (h ▸ hjz)
            have hne3 : jz ≠ i3 := fun h => hz_not3 (h ▸ hjz)
            have : jz ∈ ((Finset.univ.erase i3).erase i1).erase i2 :=
              Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne3, Finset.mem_univ jz⟩⟩⟩
            rw [hi0eq, Finset.mem_singleton] at this; exact this
          have hzS0 : z ∈ S i0 := hjz0 ▸ hjz
          have hSi0_ne1 : (S i0).card ≠ 1 := fun hc1 => by
            have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 4 => (S k).card = 1).card :=
              (Finset.card_pair hi03).symm ▸ Finset.card_le_card
                (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hc1⟩,
                  Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i3, by rw [hi3]; simp⟩)⟩)
            omega
          have hSi0_ge2 : 1 ≤ (S i0).card - 1 := by have := Finset.card_pos.mpr ⟨z, hzS0⟩; omega
          have hmatch2 : 2 ≤ (Finset.univ.filter fun j : Fin 4 => ∃ e ∈ M j, z ∈ e).card :=
            (Finset.card_pair hi12).symm ▸ Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i1, h1'.2.2.2⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i2, h2'.2.2.2⟩)⟩)
          have hsp := hdeg_split z; have hdh := hdegH_le z
          have hsum1 := Finset.single_le_sum (s := Finset.univ.filter fun j : Fin 4 => z ∈ S j)
            (f := fun j : Fin 4 => (S j).card - 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hzS0⟩)
          omega
        have hz_sum : z1 + z2 ≤ 1 := by
          dsimp only [z1, z2]; split_ifs with h1' h2'
          · exact (hz_not_both ⟨h1', h2'⟩).elim
          · omega
          · omega
          · omega
        -- Check: if A1.card = 0 or A2.card = 0, arithmetic fails immediately; if BOTH > 0, s1 <= 2, s2 <= 2!
        -- So 4 - s1 <= A2.card + z1 <= 2 + z1 and 4 - s2 <= A1.card + z2 <= 2 + z2, with z1 + z2 <= 1!
        -- Thus (8 - s1 - s2) <= (A1.card + A2.card) + 1 <= (s1 + s2 - 2*ov) + 1, forcing s1 = s2 = 2, ov = 0, A1.card = A2.card = 2!
        -- Wait: if A1.card = 2 and A2.card = 2 (disjoint subsets of D3N), then ALL 4 vertices of Nrem v are in D3N!
        have hA1_pos : A1.card > 0 := by
          by_contra h0
          have hA10 : A1.card = 0 := by omega
          have hs2_ge3 : 3 ≤ s2 := by omega
          have hA20 : A2.card = 0 := by
            by_contra hp; have := hs2_A2 (by omega); omega
          omega
        have hA2_pos : A2.card > 0 := by
          by_contra h0
          have hA20 : A2.card = 0 := by omega
          have hs1_ge3 : 3 ≤ s1 := by omega
          have hA10 : A1.card = 0 := by
            by_contra hp; have := hs1_A1 (by omega); omega
          omega
        have hs1_le2 : s1 ≤ 2 := hs1_le_S1.trans (hs1_A1 hA1_pos)
        have hs2_le2 : s2 ≤ 2 := hs2_le_S2.trans (hs2_A2 hA2_pos)
        -- Forces A1.card + A2.card >= 3, hence D3N.card >= 3!
        have hA12_sum : 3 ≤ A1.card + A2.card := by omega
        have hA12_disj : Disjoint A1 A2 := by
          rw [Finset.disjoint_left]; intro x h1' h2'
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2').1).2.1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hA1_sub h1')).1).2
        have hAsubD : A1 ∪ A2 ⊆ D3N := Finset.union_subset
          (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).2, by
            have hT := Finset.mem_filter.mp (Finset.mem_inter.mp hu).1
            have := hd_le3_non1 u (fun h => (Finset.mem_erase.mp hT.1).1 (hSingle_uniq u v h ⟨i3, hi3⟩)); omega⟩)
          (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).2, by
            have hT := Finset.mem_filter.mp (Finset.mem_inter.mp hu).1
            have := hd_le3_non1 u (fun h => (Finset.mem_erase.mp hT.1).1 (hSingle_uniq u v h ⟨i3, hi3⟩)); omega⟩)
        have hDge3 : 3 ≤ D3N.card := by
          have := Finset.card_le_card hAsubD; rw [Finset.card_union_of_disjoint hA12_disj] at this; omega
        -- Every u in D3N has Nrem u ⊆ Finset.univ \ D3N (since D3N is independent in Erem)!
        have hNu_disjD : ∀ u ∈ D3N, Nrem u ⊆ Finset.univ \ D3N := by
          intro u huD x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxD => ?_⟩
          obtain ⟨hxu, hexu⟩ := (hNrem_mem u x).mp hx
          have hdisj := hFree_disj {u, x} hexu u (by simp) x (by simp) hxu.symm
          rw [hD3N_free u huD, hD3N_free x hxD] at hdisj
          exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i0 _) (Finset.mem_insert_self i0 _)
        have hD_le3 : D3N.card ≤ 3 := by
          obtain ⟨u, huD⟩ := Finset.card_pos.mp (by omega : 0 < D3N.card)
          have h1 := Finset.card_le_card (hNu_disjD u huD)
          rw [hNrem_card u, (Finset.mem_filter.mp huD).2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
          omega
        have hD3 : D3N.card = 3 := by omega
        -- So for EVERY u ∈ D3N, Nrem u = Finset.univ \ D3N!
        have hNu_eq : ∀ u ∈ D3N, Nrem u = Finset.univ \ D3N := fun u huD =>
          Finset.eq_of_subset_of_card_le (hNu_disjD u huD)
            (by rw [hNrem_card u, (Finset.mem_filter.mp huD).2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hD3])
        -- Pick the unique w ∈ Nrem v \ D3N: w is adjacent in Erem to v and all 3 vertices of D3N, so d w >= 4 > 3!
        have hrem_pos : 0 < ((Nrem v) \ D3N).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hNrem_card v, hdv_eq4, hD3]; decide
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_pos
        have hwN : w ∈ Nrem v := (Finset.mem_sdiff.mp hw).1
        have hw_notD : w ∉ D3N := (Finset.mem_sdiff.mp hw).2
        have hwv : w ≠ v := ((hNrem_mem v w).mp hwN).1
        have hsub_w : insert v D3N ⊆ Nrem w := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hxD
          · rw [hxv]; exact (hNrem_mem w v).mpr ⟨hwv.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem v w).mp hwN).2⟩
          · have hwx : w ∈ Nrem x := by rw [hNu_eq x hxD]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notD⟩
            obtain ⟨hwx_ne, he⟩ := (hNrem_mem x w).mp hwx
            exact (hNrem_mem w x).mpr ⟨hwx_ne.symm, by rw [Finset.pair_comm]; exact he⟩
        have hv_notD : v ∉ D3N := fun hvD => ((hNrem_mem v v).mp (Finset.mem_filter.mp hvD).1).1 rfl
        have hdw4 : 4 ≤ d w := by
          have := Finset.card_le_card hsub_w
          rw [Finset.card_insert_of_notMem hv_notD, hD3, hNrem_card w] at this; exact this
        have hdw3 := hd_le3_non1 w (fun h => hwv (hSingle_uniq w v h ⟨i3, hi3⟩))
        omega
  -- CLAIM B: {v : d v = 3} induces a FOREST in Erem (Fournier condition for C = 3)!
  have hforest : ∀ B : Finset (Fin 6),
      B ⊆ Finset.univ.filter (fun v => (Erem.filter fun e => v ∈ e).card = 3) →
      B.Nonempty →
      ∃ x ∈ B, (Erem.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hB3 hBne
    by_contra hno; push Not at hno
    -- Every x in B has d x = 3 AND at least 2 neighbors inside B!
    have hdegB_ge2 : ∀ x ∈ B, 2 ≤ (Nrem x ∩ B).card := by
      intro x hxB
      have hcard_eq : (Nrem x ∩ B).card = (Erem.filter fun e => x ∈ e ∧ e ⊆ B).card := by
        refine Finset.card_bij (fun u hu => ({x, u} : Finset (Fin 6))) ?_ ?_ ?_
        · intro u hu
          have huN := (Finset.mem_inter.mp hu).1; have huB := (Finset.mem_inter.mp hu).2
          obtain ⟨_, he⟩ := (hNrem_mem x u).mp huN
          exact Finset.mem_filter.mpr ⟨he, by simp, Finset.insert_subset_iff.mpr ⟨hxB, Finset.singleton_subset_iff.mpr huB⟩⟩
        · intro u1 hu1 u2 hu2 heq
          have h1 := ((hNrem_mem x u1).mp (Finset.mem_inter.mp hu1).1).1
          have hmem : u1 ∈ ({x, u2} : Finset (Fin 6)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u1)
          exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left h1)
        · intro e he
          have he' := Finset.mem_filter.mp he
          have he2 := hH2 e (Finset.mem_sdiff.mp he'.1).1
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he'.2.1, he2]; decide : 0 < (e.erase x).card)
          have hux := (Finset.mem_erase.mp hu).1; have hue := (Finset.mem_erase.mp hu).2
          have heq : ({x, u} : Finset (Fin 6)) = e := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨he'.2.1, Finset.singleton_subset_iff.mpr hue⟩)
            (by rw [Finset.card_pair hux.symm, he2])
          exact ⟨u, Finset.mem_inter.mpr ⟨(hNrem_mem x u).mpr ⟨hux, heq.symm ▸ he'.1⟩, he'.2.2 hue⟩, heq⟩
      rw [hcard_eq]; exact hno x hxB
    have hBd3 : ∀ x ∈ B, d x = 3 := fun x hx => (Finset.mem_filter.mp (hB3 hx)).2
    have hB_ge3 : 3 ≤ B.card := by
      obtain ⟨x, hxB⟩ := hBne
      have hsub : insert x (Nrem x ∩ B) ⊆ B := Finset.insert_subset hxB Finset.inter_subset_right
      have hxnot : x ∉ Nrem x ∩ B := fun h => ((hNrem_mem x x).mp (Finset.mem_inter.mp h).1).1 rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hxnot] at hle
      have := hdegB_ge2 x hxB; omega
    -- Pick an edge {a, b} inside B with ¬ isSingleV a ∧ ¬ isSingleV b!
    have hex_edge : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ({a, b} : Finset (Fin 6)) ∈ Erem ∧ ¬ isSingleV a ∧ ¬ isSingleV b := by
      obtain ⟨a, haB, hnsa⟩ : ∃ a ∈ B, ¬ isSingleV a := by
        by_contra hall; push Not at hall
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
        exact huv (hSingle_uniq u v (hall u hu) (hall v hv))
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by have := hdegB_ge2 a haB; omega : 1 < (Nrem a ∩ B).card)
      by_cases hns1 : ¬ isSingleV b1
      · exact ⟨a, haB, b1, (Finset.mem_inter.mp hb1).2, ((hNrem_mem a b1).mp (Finset.mem_inter.mp hb1).1).1.symm,
          ((hNrem_mem a b1).mp (Finset.mem_inter.mp hb1).1).2, hnsa, hns1⟩
      · push Not at hns1
        have hns2 : ¬ isSingleV b2 := fun h2 => hb12 (hSingle_uniq b1 b2 hns1 h2)
        exact ⟨a, haB, b2, (Finset.mem_inter.mp hb2).2, ((hNrem_mem a b2).mp (Finset.mem_inter.mp hb2).1).1.symm,
          ((hNrem_mem a b2).mp (Finset.mem_inter.mp hb2).1).2, hnsa, hns2⟩
    obtain ⟨a, haB, b, hbB, hab, heab, hnsa, hnsb⟩ := hex_edge
    set P0 := Free a; set P1 := Free b
    have hP01_disj : Disjoint P0 P1 := hFree_disj {a, b} heab a (by simp) b (by simp) hab
    have hP0_c : P0.card = 2 := by
      have h1' : d a ≤ P0.card + 1 := (hFree_ge a).1 hnsa
      have h2' : d b ≤ P1.card + 1 := (hFree_ge b).1 hnsb
      have hda := hBd3 a haB; have hdb := hBd3 b hbB
      have hsum : P0.card + P1.card ≤ 4 := by rw [← Finset.card_union_of_disjoint hP01_disj]; exact (Finset.card_le_univ _).trans (by simp)
      omega
    have hP1_c : P1.card = 2 := by
      have h1' : d a ≤ P0.card + 1 := (hFree_ge a).1 hnsa
      have h2' : d b ≤ P1.card + 1 := (hFree_ge b).1 hnsb
      have hda := hBd3 a haB; have hdb := hBd3 b hbB
      have hsum : P0.card + P1.card ≤ 4 := by rw [← Finset.card_union_of_disjoint hP01_disj]; exact (Finset.card_le_univ _).trans (by simp)
      omega
    have hP01_univ : P0 ∪ P1 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_union_of_disjoint hP01_disj, hP0_c, hP1_c, Finset.card_univ, Fintype.card_fin])
    -- Define X0 = {x in B : Free x ⊆ P0} and Y0 = {y in B : Free y ⊆ P1}!
    let X0 := B.filter fun x => Free x ⊆ P0
    let Y0 := B.filter fun y => Free y ⊆ P1
    have hXY_disj : Disjoint X0 Y0 := by
      rw [Finset.disjoint_left]; intro x hxX hxY
      have hpos : 1 ≤ (Free x).card := by have := (hFree_ge x).2; have := hBd3 x (Finset.mem_filter.mp hxX).1; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Finset.disjoint_left.mp hP01_disj ((Finset.mem_filter.mp hxX).2 hi) ((Finset.mem_filter.mp hxY).2 hi)
    -- Every neighbor in B of x in X0 (if Free x = P0) lies in Y0; and in fact every edge in B with one end in X0 has the other in Y0!
    -- Wait: what if x in X0 is w0 with |Free x| = 1? Even then, if y in B is adjacent to x:
    --   - If y != w0 (|Free y| >= 2): Free y is disjoint from Free x (⊆ P0), so Free y can't be ⊆ P0 -> if y is also adjacent to another vertex of X0?
    --   EVEN BETTER: look directly at `a ∈ X0` (`Free a = P0`) and `b ∈ Y0` (`Free b = P1`)!
    --   Every neighbor of `a` in B has `Free y ⊆ P1` (so lies in `Y0`!)! Since `|Nrem a ∩ B| >= 2`, **`|Y0| >= 2`**!!
    --   Every neighbor of `b` in B has `Free x ⊆ P0` (so lies in `X0`!)! Since `|Nrem b ∩ B| >= 2`, **`|X0| >= 2`**!!
    have hY0_ge2 : 2 ≤ Y0.card := by
      have hsub : Nrem a ∩ B ⊆ Y0 := by
        intro y hy
        obtain ⟨hya, heya⟩ := (hNrem_mem a y).mp (Finset.mem_inter.mp hy).1
        have hdisj := hFree_disj {a, y} heya a (by simp) y (by simp) hya.symm
        refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hy).2, fun i hi => ?_⟩
        exact (Finset.mem_union.mp (hP01_univ.symm ▸ Finset.mem_univ i)).resolve_left (Finset.disjoint_right.mp hdisj hi)
      exact (hdegB_ge2 a haB).trans (Finset.card_le_card hsub)
    have hX0_ge2 : 2 ≤ X0.card := by
      have hsub : Nrem b ∩ B ⊆ X0 := by
        intro x hx
        obtain ⟨hxb, hexb⟩ := (hNrem_mem b x).mp (Finset.mem_inter.mp hx).1
        have hdisj := hFree_disj {b, x} hexb b (by simp) x (by simp) hxb.symm
        refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, fun i hi => ?_⟩
        exact (Finset.mem_union.mp (hP01_univ.symm ▸ Finset.mem_univ i)).resolve_right (Finset.disjoint_right.mp hdisj hi)
      exact (hdegB_ge2 b hbB).trans (Finset.card_le_card hsub)
    -- Every pair x1, x2 in X0 is NON-ADJACENT in Erem (unless both have |Free| = 1, impossible since at most one is singleV)!
    have hX0_ind : ∀ x1 ∈ X0, ∀ x2 ∈ X0, x1 ≠ x2 → ({x1, x2} : Finset (Fin 6)) ∉ Erem := by
      intro x1 h1 x2 h2 h12 he
      have hdisj := hFree_disj {x1, x2} he x1 (by simp) x2 (by simp) h12
      have hsum : (Free x1).card + (Free x2).card ≤ 2 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card (Finset.union_subset (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)).trans (le_of_eq hP0_c)
      have h1_ge := hFree_ge x1; have h2_ge := hFree_ge x2
      have hd1 := hBd3 x1 (Finset.mem_filter.mp h1).1; have hd2 := hBd3 x2 (Finset.mem_filter.mp h2).1
      by_cases hs1 : isSingleV x1
      · have hns2 : ¬ isSingleV x2 := fun hs2 => h12 (hSingle_uniq x1 x2 hs1 hs2)
        have := h2_ge.1 hns2; omega
      · have := h1_ge.1 hs1; omega
    have hY0_ind : ∀ y1 ∈ Y0, ∀ y2 ∈ Y0, y1 ≠ y2 → ({y1, y2} : Finset (Fin 6)) ∉ Erem := by
      intro y1 h1 y2 h2 h12 he
      have hdisj := hFree_disj {y1, y2} he y1 (by simp) y2 (by simp) h12
      have hsum : (Free y1).card + (Free y2).card ≤ 2 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card (Finset.union_subset (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)).trans (le_of_eq hP1_c)
      have h1_ge := hFree_ge y1; have h2_ge := hFree_ge y2
      have hd1 := hBd3 y1 (Finset.mem_filter.mp h1).1; have hd2 := hBd3 y2 (Finset.mem_filter.mp h2).1
      by_cases hs1 : isSingleV y1
      · have hns2 : ¬ isSingleV y2 := fun hs2 => h12 (hSingle_uniq y1 y2 hs1 hs2)
        have := h2_ge.1 hns2; omega
      · have := h1_ge.1 hs1; omega
    -- Show Nrem a and Nrem b are disjoint, hence partition Fin 6 into X' = Nrem b and Y' = Nrem a.
    have hNab_disj : Disjoint (Nrem a) (Nrem b) := by
      rw [Finset.disjoint_left]; intro r hra hrb
      have hfr0 : Free r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        have hda := hFree_disj {a, r} ((hNrem_mem a r).mp hra).2 a (by simp) r (by simp) ((hNrem_mem a r).mp hra).1.symm
        have hdb := hFree_disj {b, r} ((hNrem_mem b r).mp hrb).2 b (by simp) r (by simp) ((hNrem_mem b r).mp hrb).1.symm
        rcases Finset.mem_union.mp (hP01_univ.symm ▸ Finset.mem_univ i) with h0 | h1
        · exact Finset.disjoint_left.mp hda h0 hi
        · exact Finset.disjoint_left.mp hdb h1 hi
      have hdr_ge2 : 2 ≤ d r := by
        have hsub : ({a, b} : Finset (Fin 6)) ⊆ Nrem r := Finset.insert_subset_iff.mpr
          ⟨(hNrem_mem r a).mpr ⟨((hNrem_mem a r).mp hra).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem a r).mp hra).2⟩,
           Finset.singleton_subset_iff.mpr ((hNrem_mem r b).mpr ⟨((hNrem_mem b r).mp hrb).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem b r).mp hrb).2⟩)⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab, hNrem_card r] at this; exact this
      have hsr : isSingleV r := by
        by_contra hns; have := (hFree_ge r).1 hns; rw [hfr0] at this; simp at this; omega
      have hdr_eq2 : d r = 2 := by have := (hFree_ge r).2; rw [hfr0] at this; simp at this; omega
      have hNr_eq : Nrem r = {a, b} := Finset.eq_of_subset_of_card_le
        (by intro u hu; by_contra hnot
            have hsub : insert u ({a, b} : Finset (Fin 6)) ⊆ Nrem r := Finset.insert_subset hu
              (Finset.insert_subset_iff.mpr
                ⟨(hNrem_mem r a).mpr ⟨((hNrem_mem a r).mp hra).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem a r).mp hra).2⟩,
                 Finset.singleton_subset_iff.mpr ((hNrem_mem r b).mpr ⟨((hNrem_mem b r).mp hrb).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem b r).mp hrb).2⟩)⟩)
            have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hab, hNrem_card r, hdr_eq2] at this; omega)
        (by rw [Finset.card_pair hab, hNrem_card r, hdr_eq2])
      have haX0 : a ∈ X0 := Finset.mem_filter.mpr ⟨haB, Subset.rfl⟩
      have hbY0 : b ∈ Y0 := Finset.mem_filter.mpr ⟨hbB, Subset.rfl⟩
      obtain ⟨a2, ha2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haX0]; omega : 0 < (X0.erase a).card)
      obtain ⟨b2, hb2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbY0]; omega : 0 < (Y0.erase b).card)
      have ha2X := (Finset.mem_erase.mp ha2e).2; have ha2ne := (Finset.mem_erase.mp ha2e).1
      have hb2Y := (Finset.mem_erase.mp hb2e).2; have hb2ne := (Finset.mem_erase.mp hb2e).1
      have hrX0 : r ∉ X0 := fun h => hX0_ind a haX0 r h ((hNrem_mem a r).mp hra).1.symm ((hNrem_mem a r).mp hra).2
      have hrY0 : r ∉ Y0 := fun h => hY0_ind b hbY0 r h ((hNrem_mem b r).mp hrb).1.symm ((hNrem_mem b r).mp hrb).2
      have ha2_not_r : r ∉ Nrem a2 := fun h => by
        have : a2 ∈ Nrem r := (hNrem_mem r a2).mpr ⟨((hNrem_mem a2 r).mp h).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem a2 r).mp h).2⟩
        rw [hNr_eq] at this; rcases Finset.mem_insert.mp this with h1' | h2'
        · exact ha2ne h1'
        · exact Finset.disjoint_left.mp hXY_disj ha2X (Finset.mem_singleton.mp h2' ▸ hbY0)
      have hb2_not_r : r ∉ Nrem b2 := fun h => by
        have : b2 ∈ Nrem r := (hNrem_mem r b2).mpr ⟨((hNrem_mem b2 r).mp h).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem b2 r).mp h).2⟩
        rw [hNr_eq] at this; rcases Finset.mem_insert.mp this with h1' | h2'
        · exact Finset.disjoint_left.mp hXY_disj (h1' ▸ haX0) hb2Y
        · exact hb2ne (Finset.mem_singleton.mp h2')
      have hNX0 : ∀ x ∈ X0, Disjoint (Nrem x) X0 := by
        intro x hx; rw [Finset.disjoint_left]; intro u huN huX
        obtain ⟨hux, he⟩ := (hNrem_mem x u).mp huN; exact hX0_ind x hx u huX hux.symm he
      have hNY0 : ∀ y ∈ Y0, Disjoint (Nrem y) Y0 := by
        intro y hy; rw [Finset.disjoint_left]; intro u huN huY
        obtain ⟨huy, he⟩ := (hNrem_mem y u).mp huN; exact hY0_ind y hy u huY huy.symm he
      have hsub_a2 : Nrem a2 ⊆ (Finset.univ \ X0).erase r := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => ha2_not_r (h ▸ hu),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp (hNX0 a2 ha2X) hu⟩⟩
      have hsub_b2 : Nrem b2 ⊆ (Finset.univ \ Y0).erase r := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hb2_not_r (h ▸ hu),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp (hNY0 b2 hb2Y) hu⟩⟩
      have hX2 : X0.card = 2 := by
        have h1' := Finset.card_le_card hsub_a2
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrX0⟩),
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            hNrem_card a2, hBd3 a2 (Finset.mem_filter.mp ha2X).1] at h1'
        omega
      have hY2 : Y0.card = 2 := by
        have h1' := Finset.card_le_card hsub_b2
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrY0⟩),
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            hNrem_card b2, hBd3 b2 (Finset.mem_filter.mp hb2Y).1] at h1'
        omega
      have hrem1 : ((Finset.univ \ (X0 ∪ Y0)).erase r).card = 1 := by
        have hr_in : r ∈ Finset.univ \ (X0 ∪ Y0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [hrX0, hrY0]⟩
        rw [Finset.card_erase_of_mem hr_in, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_union_of_disjoint hXY_disj, hX2, hY2, Finset.card_univ, Fintype.card_fin]
      obtain ⟨r', hr'e⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ (X0 ∪ Y0)).erase r).card)
      have hr'ne : r' ≠ r := (Finset.mem_erase.mp hr'e).1
      have hr'_notXY : r' ∉ X0 ∪ Y0 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr'e).2).2
      have hEq_a2 : Nrem a2 = (Finset.univ \ X0).erase r := Finset.eq_of_subset_of_card_le hsub_a2
        (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrX0⟩),
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                hX2, hNrem_card a2, hBd3 a2 (Finset.mem_filter.mp ha2X).1])
      have hEq_b2 : Nrem b2 = (Finset.univ \ Y0).erase r := Finset.eq_of_subset_of_card_le hsub_b2
        (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrY0⟩),
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                hY2, hNrem_card b2, hBd3 b2 (Finset.mem_filter.mp hb2Y).1])
      have hr'_a2 : r' ∈ Nrem a2 := hEq_a2.symm ▸ Finset.mem_erase.mpr ⟨hr'ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r', fun h => hr'_notXY (Finset.mem_union_left _ h)⟩⟩
      have hr'_b2 : r' ∈ Nrem b2 := hEq_b2.symm ▸ Finset.mem_erase.mpr ⟨hr'ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r', fun h => hr'_notXY (Finset.mem_union_right _ h)⟩⟩
      have ha2r : a2 ≠ r := fun h => hrX0 (h ▸ ha2X)
      have hb2r : b2 ≠ r := fun h => hrY0 (h ▸ hb2Y)
      have hFa2 : Free a2 = P0 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp ha2X).2
        (by rw [hP0_c]; have := (hFree_ge a2).1 (fun h => ha2r (hSingle_uniq a2 r h hsr)); have := hBd3 a2 (Finset.mem_filter.mp ha2X).1; omega)
      have hFb2 : Free b2 = P1 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hb2Y).2
        (by rw [hP1_c]; have := (hFree_ge b2).1 (fun h => hb2r (hSingle_uniq b2 r h hsr)); have := hBd3 b2 (Finset.mem_filter.mp hb2Y).1; omega)
      have hdr'_ge2 : 2 ≤ d r' := by
        have ha2b2 : a2 ≠ b2 := fun h => Finset.disjoint_left.mp hXY_disj ha2X (h ▸ hb2Y)
        have hsub : ({a2, b2} : Finset (Fin 6)) ⊆ Nrem r' := Finset.insert_subset_iff.mpr
          ⟨(hNrem_mem r' a2).mpr ⟨((hNrem_mem a2 r').mp hr'_a2).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem a2 r').mp hr'_a2).2⟩,
           Finset.singleton_subset_iff.mpr ((hNrem_mem r' b2).mpr ⟨((hNrem_mem b2 r').mp hr'_b2).1.symm, by rw [Finset.pair_comm]; exact ((hNrem_mem b2 r').mp hr'_b2).2⟩)⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair ha2b2, hNrem_card r'] at this; exact this
      have hFr'_pos : 1 ≤ (Free r').card := by
        have := (hFree_ge r').1 (fun h => hr'ne (hSingle_uniq r' r h hsr)); omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hFr'_pos
      have hda2 := hFree_disj {a2, r'} ((hNrem_mem a2 r').mp hr'_a2).2 a2 (by simp) r' (by simp) ((hNrem_mem a2 r').mp hr'_a2).1.symm
      have hdb2 := hFree_disj {b2, r'} ((hNrem_mem b2 r').mp hr'_b2).2 b2 (by simp) r' (by simp) ((hNrem_mem b2 r').mp hr'_b2).1.symm
      rw [hFa2] at hda2; rw [hFb2] at hdb2
      rcases Finset.mem_union.mp (hP01_univ.symm ▸ Finset.mem_univ i) with h0 | h1
      · exact Finset.disjoint_left.mp hda2 h0 hi
      · exact Finset.disjoint_left.mp hdb2 h1 hi
    have htight_S2 : ∀ v : Fin 6, d v = 3 → ¬ isSingleV v → (Free v).card = 2 →
        ∀ i : Fin 4, v ∈ S i → (S i).card = 2 := by
      intro v hdv hns hfv i0 hvi0
      have hSi0_ge2 : 2 ≤ (S i0).card := by
        have hpos : 1 ≤ (S i0).card := Finset.card_pos.mpr ⟨v, hvi0⟩
        by_contra hlt
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (S i0).card = 1)
        exact hns ⟨i0, (Finset.mem_singleton.mp (hx ▸ hvi0)) ▸ hx⟩
      set Cs := Finset.univ.filter fun i : Fin 4 => v ∈ S i
      set Cm := Finset.univ.filter fun i : Fin 4 => ∃ e ∈ M i, v ∈ e
      have hpart4 : (Free v).card + Cs.card + Cm.card = 4 := by
        have hd1 : Disjoint (Free v) Cs := by
          rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
        have hd2 : Disjoint (Free v ∪ Cs) Cm := by
          rw [Finset.disjoint_left]; intro j h1 h2
          obtain ⟨e, heMj, hve⟩ := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with hf | hs
          · exact (Finset.mem_filter.mp hf).2.2 e heMj hve
          · exact Finset.disjoint_left.mp (hM.2.1 j e heMj) hve (Finset.mem_filter.mp hs).2
        have hu : (Free v ∪ Cs) ∪ Cm = Finset.univ := by
          ext j; simp only [Free, Cs, Cm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hs : v ∈ S j
          · exact Or.inl (Or.inr hs)
          · by_cases hm : ∃ e ∈ M j, v ∈ e
            · exact Or.inr hm
            · push Not at hm; exact Or.inl (Or.inl ⟨hs, hm⟩)
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu, Finset.card_univ, Fintype.card_fin]
      have hsum_le : ∑ i ∈ Cs, ((S i).card - 1) ≤ 5 - (d v + Cm.card) := by
        have h1 := hdegH_le v; have h2 := hdeg_split v
        change _ + ∑ i ∈ Cs, ((S i).card - 1) ≤ 5 at h1
        change d v + Cm.card = _ at h2
        omega
      have hge1 : ∀ i ∈ Cs, 1 ≤ (S i).card - 1 := fun i hi => by
        have hvi := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨v, hvi⟩
        by_contra hlt
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (S i).card = 1)
        exact hns ⟨i, (Finset.mem_singleton.mp (hx ▸ hvi)) ▸ hx⟩
      have hsplit : ∑ i ∈ Cs, ((S i).card - 1) = ((S i0).card - 1) + ∑ i ∈ Cs.erase i0, ((S i).card - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hvi0⟩)]
      have hrest : (Cs.erase i0).card ≤ ∑ i ∈ Cs.erase i0, ((S i).card - 1) := by
        calc (Cs.erase i0).card = ∑ _i ∈ Cs.erase i0, 1 := by simp
          _ ≤ ∑ i ∈ Cs.erase i0, ((S i).card - 1) := Finset.sum_le_sum fun i hi => hge1 i (Finset.mem_erase.mp hi).2
      have her : (Cs.erase i0).card + 1 = Cs.card := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hvi0⟩)
      omega
    have hno_free_pair : ∀ (u0 u1 u2 v0 v1 v2 : Fin 6) (j0 j1 j2 j3 : Fin 4),
        u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 → v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
        Disjoint ({u0, u1, u2} : Finset (Fin 6)) ({v0, v1, v2} : Finset (Fin 6)) →
        ({u0, u1, u2} : Finset (Fin 6)) ∪ {v0, v1, v2} = Finset.univ →
        j0 ≠ j1 → j2 ≠ j3 →
        Disjoint ({j0, j1} : Finset (Fin 4)) ({j2, j3} : Finset (Fin 4)) →
        ({j0, j1} : Finset (Fin 4)) ∪ {j2, j3} = Finset.univ →
        Free u0 = {j0, j1} → Free u1 = {j0, j1} → Free v0 = {j2, j3} →
        Nrem u0 = {v0, v1, v2} → Nrem v0 = {u0, u1, u2} →
        (∀ i, u0 ∈ S i → (S i).card = 2) →
        (∀ i, u1 ∈ S i → (S i).card = 2) →
        (∀ i, v0 ∈ S i → (S i).card = 2) → False := by
      intro u0 u1 u2 v0 v1 v2 j0 j1 j2 j3 hu01 hu02 hu12 hv01 hv02 hv12 hUV_disj hUV_univ hj01 hj23 hJ_disj hJ_univ hFu0 hFu1 hFv0 hNu0 hNv0 hSu0 hSu1 hSv0
      have huv : ∀ x ∈ ({u0, u1, u2} : Finset (Fin 6)), ∀ y ∈ ({v0, v1, v2} : Finset (Fin 6)), x ≠ y :=
        fun x hx y hy h => Finset.disjoint_left.mp hUV_disj hx (h ▸ hy)
      have hjj : ∀ a' ∈ ({j0, j1} : Finset (Fin 4)), ∀ b' ∈ ({j2, j3} : Finset (Fin 4)), a' ≠ b' :=
        fun a' ha' b' hb' h => Finset.disjoint_left.mp hJ_disj ha' (h ▸ hb')
      have hu0_Y : ∀ y ∈ ({v0, v1, v2} : Finset (Fin 6)), ({u0, y} : Finset (Fin 6)) ∈ Erem := fun y hy =>
        ((hNrem_mem u0 y).mp (hNu0.symm ▸ hy)).2
      have hv0_X : ∀ x ∈ ({u0, u1, u2} : Finset (Fin 6)), ({v0, x} : Finset (Fin 6)) ∈ Erem := fun x hx =>
        ((hNrem_mem v0 x).mp (hNv0.symm ▸ hx)).2
      have hSu0_sub : ∀ i, u0 ∈ S i → i ∈ ({j2, j3} : Finset (Fin 4)) ∧ S i ⊆ {u0, u1, u2} := by
        intro i hi
        have hni : i ∉ ({j0, j1} : Finset (Fin 4)) := fun h => (Finset.mem_filter.mp (hFu0.symm ▸ h)).2.1 hi
        have hi23 : i ∈ ({j2, j3} : Finset (Fin 4)) := (Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ i)).resolve_left hni
        refine ⟨hi23, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ z) with hU | hV
        · exact hU
        · exfalso
          exact hH_noS {u0, z} (Finset.mem_sdiff.mp (hu0_Y z hV)).1 i
            (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hz⟩)
      have hSv0_sub : ∀ i, v0 ∈ S i → i ∈ ({j0, j1} : Finset (Fin 4)) ∧ S i ⊆ {v0, v1, v2} := by
        intro i hi
        have hni : i ∉ ({j2, j3} : Finset (Fin 4)) := fun h => (Finset.mem_filter.mp (hFv0.symm ▸ h)).2.1 hi
        have hi01 : i ∈ ({j0, j1} : Finset (Fin 4)) := (Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ i)).resolve_right hni
        refine ⟨hi01, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ z) with hU | hV
        · exfalso
          exact hH_noS {v0, z} (Finset.mem_sdiff.mp (hv0_X z hU)).1 i
            (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hz⟩)
        · exact hV
      have hmatch_Y : ∀ i ∈ ({j0, j1} : Finset (Fin 4)), ∀ y ∈ ({v0, v1, v2} : Finset (Fin 6)), y ∉ S i →
          ∃ w : Fin 6, w ≠ y ∧ w ≠ u0 ∧ w ≠ u1 ∧ w ∉ S i ∧ ({y, w} : Finset (Fin 6)) ∈ M i := by
        intro i hi y hy hyS
        have hfi : i ∈ Free u0 := hFu0.symm ▸ hi
        have hny : i ∉ Free y := fun hfy =>
          Finset.disjoint_left.mp (hFree_disj {u0, y} (hu0_Y y hy) u0 (by simp) y (by simp) (huv u0 (by simp) y hy)) hfi hfy
        have hexM : ∃ e ∈ M i, y ∈ e := by
          by_contra hno; push Not at hno; exact hny (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyS, hno⟩)
        obtain ⟨e, heMi, hye⟩ := hexM
        obtain ⟨w, hwe⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hye, hH2 e (hM.1 i heMi)]; decide : 0 < (e.erase y).card)
        have hwy := (Finset.mem_erase.mp hwe).1; have hw_in := (Finset.mem_erase.mp hwe).2
        have heq : ({y, w} : Finset (Fin 6)) = e := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hye, Finset.singleton_subset_iff.mpr hw_in⟩)
          (by rw [Finset.card_pair hwy.symm, hH2 e (hM.1 i heMi)])
        have hwu0 : w ≠ u0 := fun h => (Finset.mem_filter.mp (hFu0.symm ▸ hi)).2.2 e heMi (h ▸ hw_in)
        have hwu1 : w ≠ u1 := fun h => (Finset.mem_filter.mp (hFu1.symm ▸ hi)).2.2 e heMi (h ▸ hw_in)
        have hwS : w ∉ S i := Finset.disjoint_left.mp (hM.2.1 i e heMi) hw_in
        exact ⟨w, hwy, hwu0, hwu1, hwS, heq.symm ▸ heMi⟩
      have hmatch_X : ∀ i ∈ ({j2, j3} : Finset (Fin 4)), ∀ x ∈ ({u0, u1, u2} : Finset (Fin 6)), x ∉ S i →
          ∃ w : Fin 6, w ≠ x ∧ w ≠ v0 ∧ w ∉ S i ∧ ({x, w} : Finset (Fin 6)) ∈ M i := by
        intro i hi x hx hxS
        have hfi : i ∈ Free v0 := hFv0.symm ▸ hi
        have hnx : i ∉ Free x := fun hfx =>
          Finset.disjoint_left.mp (hFree_disj {v0, x} (hv0_X x hx) v0 (by simp) x (by simp) (huv x hx v0 (by simp)).symm) hfi hfx
        have hexM : ∃ e ∈ M i, x ∈ e := by
          by_contra hno; push Not at hno; exact hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxS, hno⟩)
        obtain ⟨e, heMi, hxe⟩ := hexM
        obtain ⟨w, hwe⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxe, hH2 e (hM.1 i heMi)]; decide : 0 < (e.erase x).card)
        have hwx := (Finset.mem_erase.mp hwe).1; have hw_in := (Finset.mem_erase.mp hwe).2
        have heq : ({x, w} : Finset (Fin 6)) = e := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hxe, Finset.singleton_subset_iff.mpr hw_in⟩)
          (by rw [Finset.card_pair hwx.symm, hH2 e (hM.1 i heMi)])
        have hwv0 : w ≠ v0 := fun h => (Finset.mem_filter.mp (hFv0.symm ▸ hi)).2.2 e heMi (h ▸ hw_in)
        have hwS : w ∉ S i := Finset.disjoint_left.mp (hM.2.1 i e heMi) hw_in
        exact ⟨w, hwx, hwv0, hwS, heq.symm ▸ heMi⟩
      have hErem_notM : ∀ i e, e ∈ Erem → e ∉ M i := fun i e he hMi =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hMi⟩)
      have hS_notM : ∀ i k e, e ⊆ S i → e ∉ M k := fun i k e hsub hMk =>
        hH_noS e (hM.1 k hMk) i hsub
      have hpair_eq : ∀ {a b x y z : Fin 4}, x ∈ ({a, b} : Finset (Fin 4)) → y ∈ ({a, b} : Finset (Fin 4)) →
          z ∈ ({a, b} : Finset (Fin 4)) → y ≠ x → z ≠ x → z = y := by
        intro a b x y z hx hy hz hyx hzx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> rcases hz with hz | hz
        · exact (hyx hy).elim
        · exact (hyx hy).elim
        · exact (hzx hz).elim
        · exact hz.trans hy.symm
        · exact hz.trans hy.symm
        · exact (hzx hz).elim
        · exact (hyx hy).elim
        · exact (hyx hy).elim
      have hpair_ex : ∀ {a b x y z : Fin 4}, x ∈ ({a, b} : Finset (Fin 4)) → y ∈ ({a, b} : Finset (Fin 4)) →
          z ∈ ({a, b} : Finset (Fin 4)) → y ≠ x → z ≠ x → z ≠ y → False := fun hx hy hz hyx hzx hzy =>
        hzy (hpair_eq hx hy hz hyx hzx)
      have hkill_both_u2 : ∀ (p0 p1 : Fin 4), p0 ∈ ({j0, j1} : Finset (Fin 4)) → p1 ∈ ({j0, j1} : Finset (Fin 4)) →
          ({u2, v2} : Finset (Fin 6)) ∈ M p0 → ({u2, v1} : Finset (Fin 6)) ∈ M p1 →
          u0 ∉ S j0 → u0 ∉ S j1 → u1 ∉ S j0 → u1 ∉ S j1 → u2 ∉ S j0 → u2 ∉ S j1 → False := by
        intro p0 p1 hp0 hp1 hm2 hm1 hu0j0 hu0j1 hu1j0 hu1j1 hu2j0 hu2j1
        obtain ⟨k, hku0⟩ := hcov u0
        have hk23 := (hSu0_sub k hku0).1
        obtain ⟨k', hk'23, hkk'⟩ : ∃ k' ∈ ({j2, j3} : Finset (Fin 4)), k' ≠ k := by
          rcases Finset.mem_insert.mp hk23 with h1 | h2
          · exact ⟨j3, by simp, fun h => hj23 (h1.symm.trans h.symm)⟩
          · exact ⟨j2, by simp, fun h => hj23 (h.trans (Finset.mem_singleton.mp h2))⟩
        have hSk_eq : S k = {u0, u1} ∨ S k = {u0, u2} := by
          have hsub := (hSu0_sub k hku0).2; have hc2 := hSu0 k hku0
          obtain ⟨z, hze⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hku0, hc2]; decide : 0 < ((S k).erase u0).card)
          have hzu0 := (Finset.mem_erase.mp hze).1; have hzSk := (Finset.mem_erase.mp hze).2
          have hseq : S k = {u0, z} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hku0, Finset.singleton_subset_iff.mpr hzSk⟩)
            (by rw [Finset.card_pair hzu0.symm, hc2])).symm
          have hzU := hsub hzSk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
          rcases hzU with h | h | h
          · exact (hzu0 h).elim
          · exact Or.inl (h ▸ hseq)
          · exact Or.inr (h ▸ hseq)
        have hno_u0u1 : ∀ q ∈ ({j2, j3} : Finset (Fin 4)), S q = {u0, u1} → False := by
          intro q hq hSq
          have hu2_not : u2 ∉ S q := by rw [hSq]; simp [hu02.symm, hu12.symm]
          obtain ⟨w, hwu2, hwv0, hwS, hMw⟩ := hmatch_X q hq u2 (by simp) hu2_not
          rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
            rcases hU with h | h | h
            · rw [h] at hwS; exact hwS (hSq ▸ by simp)
            · rw [h] at hwS; exact hwS (hSq ▸ by simp)
            · exact hwu2 h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hV
            rcases hV with h | h | h
            · exact hwv0 h
            · rw [h] at hMw; exact Finset.disjoint_left.mp (hM.2.2.2 q p1 (hjj p1 hp1 q hq).symm) hMw hm1
            · rw [h] at hMw; exact Finset.disjoint_left.mp (hM.2.2.2 q p0 (hjj p0 hp0 q hq).symm) hMw hm2
        rcases hSk_eq with hSk01 | hSk02
        · exact hno_u0u1 k hk23 hSk01
        · have hu1_in_k' : u1 ∈ S k' := by
            obtain ⟨c, hc⟩ := hcov u1
            have hc23 : c ∈ ({j2, j3} : Finset (Fin 4)) := by
              rcases Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ c) with h01 | h23
              · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at h01
                rcases h01 with h | h
                · exact hu1j0 (h ▸ hc)
                · exact hu1j1 (h ▸ hc)
              · exact h23
            have hck : c ≠ k := fun h => by rw [h, hSk02] at hc; simp [hu01.symm, hu12] at hc
            exact (hpair_eq hk23 hk'23 hc23 hkk' hck) ▸ hc
          by_cases hu0k' : u0 ∈ S k'
          · have hSk'01 : S k' = {u0, u1} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hu0k', Finset.singleton_subset_iff.mpr hu1_in_k'⟩)
              (by rw [Finset.card_pair hu01, hSu0 k' hu0k'])).symm
            exact hno_u0u1 k' hk'23 hSk'01
          · obtain ⟨w, hwu0, hwv0, hwS, hMw⟩ := hmatch_X k' hk'23 u0 (by simp) hu0k'
            rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
              rcases hU with h | h | h
              · exact hwu0 h
              · exact hwS (h ▸ hu1_in_k')
              · rw [h] at hMw; exact hS_notM k k' {u0, u2} (by rw [hSk02]) hMw
            · exact hErem_notM k' {u0, w} (hu0_Y w hV) hMw
      obtain ⟨q0, hq0v0⟩ := hcov v0
      have hq0_01 := (hSv0_sub q0 hq0v0).1
      obtain ⟨q1, hq1_01, hq01⟩ : ∃ q1 ∈ ({j0, j1} : Finset (Fin 4)), q1 ≠ q0 := by
        rcases Finset.mem_insert.mp hq0_01 with h1 | h2
        · exact ⟨j1, by simp, fun h => hj01 (h1.symm.trans h.symm)⟩
        · exact ⟨j0, by simp, fun h => hj01 (h.trans (Finset.mem_singleton.mp h2))⟩
      have hq_eq : ∀ z, (z ∉ S q0 ∧ z ∉ S q1) ↔ (z ∉ S j0 ∧ z ∉ S j1) := by
        intro z
        have hj0q : j0 = q0 ∨ j0 = q1 := by
          by_cases h : j0 = q0
          · exact Or.inl h
          · exact Or.inr (hpair_eq hq0_01 hq1_01 (by simp) hq01 h)
        have hj1q : j1 = q0 ∨ j1 = q1 := by
          by_cases h : j1 = q0
          · exact Or.inl h
          · exact Or.inr (hpair_eq hq0_01 hq1_01 (by simp) hq01 h)
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨by rcases hj0q with h | h <;> rw [h] <;> assumption,
                 by rcases hj1q with h | h <;> rw [h] <;> assumption⟩
        · rintro ⟨h0, h1⟩
          have hq0m := hq0_01; have hq1m := hq1_01
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq0m hq1m
          exact ⟨by rcases hq0m with h | h <;> rw [h] <;> assumption,
                 by rcases hq1m with h | h <;> rw [h] <;> assumption⟩
      obtain ⟨y1, y2, hy12_eq, hy1ne, hy2ne, hy12ne, hSq0⟩ : ∃ y1 y2 : Fin 6,
          ({v0, y1, y2} : Finset (Fin 6)) = {v0, v1, v2} ∧ y1 ≠ v0 ∧ y2 ≠ v0 ∧ y1 ≠ y2 ∧ S q0 = {v0, y1} := by
        have hsub := (hSv0_sub q0 hq0v0).2; have hc2 := hSv0 q0 hq0v0
        obtain ⟨z, hze⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq0v0, hc2]; decide : 0 < ((S q0).erase v0).card)
        have hzv0 := (Finset.mem_erase.mp hze).1; have hzS := (Finset.mem_erase.mp hze).2
        have hseq : S q0 = {v0, z} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hq0v0, Finset.singleton_subset_iff.mpr hzS⟩)
          (by rw [Finset.card_pair hzv0.symm, hc2])).symm
        have hzV := hsub hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
        rcases hzV with h | h | h
        · exact (hzv0 h).elim
        · exact ⟨v1, v2, rfl, hv01.symm, hv02.symm, hv12, h ▸ hseq⟩
        · exact ⟨v2, v1, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hv02.symm, hv01.symm, hv12.symm, h ▸ hseq⟩
      have hkill_y : ∀ (p0 p1 : Fin 4), p0 ∈ ({j0, j1} : Finset (Fin 4)) → p1 ∈ ({j0, j1} : Finset (Fin 4)) →
          ({u2, y2} : Finset (Fin 6)) ∈ M p0 → ({u2, y1} : Finset (Fin 6)) ∈ M p1 →
          u0 ∉ S q0 → u0 ∉ S q1 → u1 ∉ S q0 → u1 ∉ S q1 → u2 ∉ S q0 → u2 ∉ S q1 → False := by
        intro p0 p1 hp0 hp1 hmy2 hmy1 h1 h2 h3 h4 h5 h6
        have hy1_mem : y1 ∈ ({v0, v1, v2} : Finset (Fin 6)) := hy12_eq ▸ by simp
        have hy2_mem : y2 ∈ ({v0, v1, v2} : Finset (Fin 6)) := hy12_eq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem hy2_mem
        have h0' := (hq_eq u0).mp ⟨h1, h2⟩; have h1' := (hq_eq u1).mp ⟨h3, h4⟩; have h2' := (hq_eq u2).mp ⟨h5, h6⟩
        rcases hy1_mem with h1v | h1v | h1v
        · exact (hy1ne h1v).elim
        · rcases hy2_mem with h2v | h2v | h2v
          · exact (hy2ne h2v).elim
          · exact (hy12ne (h1v.trans h2v.symm)).elim
          · rw [h2v] at hmy2; rw [h1v] at hmy1
            exact hkill_both_u2 p0 p1 hp0 hp1 hmy2 hmy1 h0'.1 h0'.2 h1'.1 h1'.2 h2'.1 h2'.2
        · rcases hy2_mem with h2v | h2v | h2v
          · exact (hy2ne h2v).elim
          · rw [h2v] at hmy2; rw [h1v] at hmy1
            exact hkill_both_u2 p1 p0 hp1 hp0 hmy1 hmy2 h0'.1 h0'.2 h1'.1 h1'.2 h2'.1 h2'.2
          · exact (hy12ne (h1v.trans h2v.symm)).elim
      have hy2_inV : y2 ∈ ({v0, v1, v2} : Finset (Fin 6)) := hy12_eq ▸ by simp
      have hy1_inV : y1 ∈ ({v0, v1, v2} : Finset (Fin 6)) := hy12_eq ▸ by simp
      have hM_q0_u2y2 : ({u2, y2} : Finset (Fin 6)) ∈ M q0 := by
        have hy2_notS : y2 ∉ S q0 := by rw [hSq0]; simp [hy2ne, hy12ne.symm]
        obtain ⟨w, hwy2, hwu0, hwu1, hwS, hMw⟩ := hmatch_Y q0 hq0_01 y2 hy2_inV hy2_notS
        have hwu2 : w = u2 := by
          rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
            rcases hU with h | h | h
            · exact (hwu0 h).elim
            · exact (hwu1 h).elim
            · exact h
          · rw [← hy12_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
            rcases hV with h | h | h
            · rw [h] at hwS; exact (hwS (hSq0 ▸ by simp)).elim
            · rw [h] at hwS; exact (hwS (hSq0 ▸ by simp)).elim
            · exact (hwy2 h).elim
        rw [hwu2, Finset.pair_comm] at hMw; exact hMw
      have hu0_nq0 : u0 ∉ S q0 := fun h => huv u0 (by simp) u0 ((hSv0_sub q0 hq0v0).2 h) rfl
      have hu1_nq0 : u1 ∉ S q0 := fun h => huv u1 (by simp) u1 ((hSv0_sub q0 hq0v0).2 h) rfl
      have hu2_nq0 : u2 ∉ S q0 := fun h => huv u2 (by simp) u2 ((hSv0_sub q0 hq0v0).2 h) rfl
      have hu0_nq1 : u0 ∉ S q1 := (Finset.mem_filter.mp (hFu0.symm ▸ hq1_01)).2.1
      have hu1_nq1 : u1 ∉ S q1 := (Finset.mem_filter.mp (hFu1.symm ▸ hq1_01)).2.1
      by_cases hv0_q1 : v0 ∈ S q1
      · have hSq1 : S q1 = {v0, y2} := by
          have hsub := (hSv0_sub q1 hv0_q1).2; have hc2 := hSv0 q1 hv0_q1
          obtain ⟨z, hze⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv0_q1, hc2]; decide : 0 < ((S q1).erase v0).card)
          have hzv0 := (Finset.mem_erase.mp hze).1; have hzS := (Finset.mem_erase.mp hze).2
          have hzV := hsub hzS; rw [← hy12_eq] at hzV; simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
          have hzy2 : z = y2 := by
            rcases hzV with h | h | h
            · exact (hzv0 h).elim
            · exfalso
              rw [h] at hzS
              have hsub_i : ({v0, y1} : Finset (Fin 6)) ⊆ S q0 ∩ S q1 :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hq0v0, hv0_q1⟩,
                  Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hSq0 ▸ by simp, hzS⟩)⟩
              have h2 := Finset.card_le_card hsub_i; rw [Finset.card_pair hy1ne.symm] at h2
              have := hlin q0 q1 hq01.symm; omega
            · exact h
          rw [hzy2] at hzS
          exact (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hv0_q1, Finset.singleton_subset_iff.mpr hzS⟩)
            (by rw [Finset.card_pair hy2ne.symm, hc2])).symm
        have hy1_nq1 : y1 ∉ S q1 := by rw [hSq1]; simp [hy1ne, hy12ne]
        obtain ⟨w, hwy1, hwu0, hwu1, hwS, hMw⟩ := hmatch_Y q1 hq1_01 y1 hy1_inV hy1_nq1
        have hwu2 : w = u2 := by
          rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
            rcases hU with h | h | h
            · exact (hwu0 h).elim
            · exact (hwu1 h).elim
            · exact h
          · rw [← hy12_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
            rcases hV with h | h | h
            · rw [h] at hwS; exact (hwS (hSq1 ▸ by simp)).elim
            · exact (hwy1 h).elim
            · rw [h] at hwS; exact (hwS (hSq1 ▸ by simp)).elim
        rw [hwu2, Finset.pair_comm] at hMw
        have hu2_nq1 : u2 ∉ S q1 := fun h => huv u2 (by simp) u2 ((hSv0_sub q1 hv0_q1).2 h) rfl
        exact hkill_y q0 q1 hq0_01 hq1_01 hM_q0_u2y2 hMw hu0_nq0 hu0_nq1 hu1_nq0 hu1_nq1 hu2_nq0 hu2_nq1
      · obtain ⟨w0, hw0v0, hw0u0, hw0u1, hw0S, hMw0⟩ := hmatch_Y q1 hq1_01 v0 (by simp) hv0_q1
        have hw0_y2 : w0 = y2 := by
          rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w0) with hU | hV
          · exact (hErem_notM q1 {v0, w0} (hv0_X w0 hU) hMw0).elim
          · rw [← hy12_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
            rcases hV with h | h | h
            · exact (hw0v0 h).elim
            · rw [h] at hMw0; exact (hS_notM q0 q1 {v0, y1} (by rw [hSq0]) hMw0).elim
            · exact h
        rw [hw0_y2] at hMw0
        have hy2_nq1 : y2 ∉ S q1 := Finset.disjoint_left.mp (hM.2.1 q1 {v0, y2} hMw0) (by simp)
        by_cases hy1_q1 : y1 ∈ S q1
        · have hy2_nq0 : y2 ∉ S q0 := by rw [hSq0]; simp [hy2ne, hy12ne.symm]
          obtain ⟨k, hku0⟩ := hcov u0
          have hk23 := (hSu0_sub k hku0).1
          obtain ⟨k', hk'23, hkk'⟩ : ∃ k' ∈ ({j2, j3} : Finset (Fin 4)), k' ≠ k := by
            rcases Finset.mem_insert.mp hk23 with h1 | h2
            · exact ⟨j3, by simp, fun h => hj23 (h1.symm.trans h.symm)⟩
            · exact ⟨j2, by simp, fun h => hj23 (h.trans (Finset.mem_singleton.mp h2))⟩
          have hSk_eq : S k = {u0, u1} ∨ S k = {u0, u2} := by
            have hsub := (hSu0_sub k hku0).2; have hc2 := hSu0 k hku0
            obtain ⟨z, hze⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hku0, hc2]; decide : 0 < ((S k).erase u0).card)
            have hzu0 := (Finset.mem_erase.mp hze).1; have hzS := (Finset.mem_erase.mp hze).2
            have hseq : S k = {u0, z} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hku0, Finset.singleton_subset_iff.mpr hzS⟩)
              (by rw [Finset.card_pair hzu0.symm, hc2])).symm
            have hzU := hsub hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
            rcases hzU with h | h | h
            · exact (hzu0 h).elim
            · exact Or.inl (h ▸ hseq)
            · exact Or.inr (h ▸ hseq)
          have hy2_k' : y2 ∈ S k' := by
            obtain ⟨c, hc⟩ := hcov y2
            have hcq0 : c ≠ q0 := fun h => hy2_nq0 (h ▸ hc)
            have hcq1 : c ≠ q1 := fun h => hy2_nq1 (h ▸ hc)
            have hck : c ≠ k := fun h => huv y2 ((hSu0_sub k hku0).2 (h ▸ hc)) y2 hy2_inV rfl
            have hc23 : c ∈ ({j2, j3} : Finset (Fin 4)) := by
              rcases Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ c) with h01 | h23
              · exact (hpair_ex hq0_01 hq1_01 h01 hq01 hcq0 hcq1).elim
              · exact h23
            exact (hpair_eq hk23 hk'23 hc23 hkk' hck) ▸ hc
          have hu0_nk' : u0 ∉ S k' := fun h =>
            hH_noS {u0, y2} (Finset.mem_sdiff.mp (hu0_Y y2 hy2_inV)).1 k'
              (Finset.insert_subset_iff.mpr ⟨h, Finset.singleton_subset_iff.mpr hy2_k'⟩)
          obtain ⟨w, hwu0, hwv0, hwS, hMw⟩ := hmatch_X k' hk'23 u0 (by simp) hu0_nk'
          rcases hSk_eq with hSk01 | hSk02
          · have hwu2 : w = u2 := by
              rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
                rcases hU with h | h | h
                · exact (hwu0 h).elim
                · rw [h] at hMw; exact (hS_notM k k' {u0, u1} (by rw [hSk01]) hMw).elim
                · exact h
              · exact (hErem_notM k' {u0, w} (hu0_Y w hV) hMw).elim
            rw [hwu2] at hwS
            have hu2_q1 : u2 ∈ S q1 := by
              obtain ⟨c, hc⟩ := hcov u2
              have hcq0 : c ≠ q0 := fun h => hu2_nq0 (h ▸ hc)
              have hck : c ≠ k := fun h => by rw [h, hSk01] at hc; simp [hu02.symm, hu12.symm] at hc
              have hck' : c ≠ k' := fun h => hwS (h ▸ hc)
              rcases Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ c) with h01 | h23
              · exact (hpair_eq hq0_01 hq1_01 h01 hq01 hcq0) ▸ hc
              · exact (hpair_ex hk23 hk'23 h23 hkk' hck hck').elim
            have hu2_nk : u2 ∉ S k := by rw [hSk01]; simp [hu02.symm, hu12.symm]
            obtain ⟨z, hzu2, hzv0, hzS, hMz⟩ := hmatch_X k hk23 u2 (by simp) hu2_nk
            rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ z) with hU | hV
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
              rcases hU with h | h | h
              · rw [h] at hzS; exact hzS (hSk01 ▸ by simp)
              · rw [h] at hzS; exact hzS (hSk01 ▸ by simp)
              · exact hzu2 h
            · rw [← hy12_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
              rcases hV with h | h | h
              · exact hzv0 h
              · rw [h] at hMz; exact hS_notM q1 k {u2, y1} (Finset.insert_subset_iff.mpr ⟨hu2_q1, Finset.singleton_subset_iff.mpr hy1_q1⟩) hMz
              · rw [h] at hMz; exact Finset.disjoint_left.mp (hM.2.2.2 k q0 (hjj q0 hq0_01 k hk23).symm) hMz hM_q0_u2y2
          · have hu1_k' : u1 ∈ S k' := by
              obtain ⟨c, hc⟩ := hcov u1
              have hcq0 : c ≠ q0 := fun h => hu1_nq0 (h ▸ hc)
              have hcq1 : c ≠ q1 := fun h => hu1_nq1 (h ▸ hc)
              have hck : c ≠ k := fun h => by rw [h, hSk02] at hc; simp [hu01.symm, hu12] at hc
              have hc23 : c ∈ ({j2, j3} : Finset (Fin 4)) := by
                rcases Finset.mem_union.mp (hJ_univ.symm ▸ Finset.mem_univ c) with h01 | h23
                · exact (hpair_ex hq0_01 hq1_01 h01 hq01 hcq0 hcq1).elim
                · exact h23
              exact (hpair_eq hk23 hk'23 hc23 hkk' hck) ▸ hc
            rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w) with hU | hV
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
              rcases hU with h | h | h
              · exact hwu0 h
              · exact hwS (h ▸ hu1_k')
              · rw [h] at hMw; exact hS_notM k k' {u0, u2} (by rw [hSk02]) hMw
            · exact hErem_notM k' {u0, w} (hu0_Y w hV) hMw
        · obtain ⟨w1, hw1y1, hw1u0, hw1u1, hw1S, hMw1⟩ := hmatch_Y q1 hq1_01 y1 hy1_inV hy1_q1
          have hw1_u2 : w1 = u2 := by
            rcases Finset.mem_union.mp (hUV_univ.symm ▸ Finset.mem_univ w1) with hU | hV
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
              rcases hU with h | h | h
              · exact (hw1u0 h).elim
              · exact (hw1u1 h).elim
              · exact h
            · rw [← hy12_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
              rcases hV with h | h | h
              · rw [h] at hMw1
                have hdj := Finset.disjoint_left.mp (hM.2.2.1 q1 {y1, v0} hMw1 {v0, y2} hMw0
                  (fun he => hy2ne (by
                    have : y1 ∈ ({v0, y2} : Finset (Fin 6)) := he ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h1' | h2'
                    · exact (hy1ne h1').elim
                    · exact (hy12ne h2').elim)))
                exact (hdj (by simp : v0 ∈ ({y1, v0} : Finset (Fin 6))) (by simp)).elim
              · exact (hw1y1 h).elim
              · rw [h] at hMw1
                have hdj := Finset.disjoint_left.mp (hM.2.2.1 q1 {y1, y2} hMw1 {v0, y2} hMw0
                  (fun he => hy1ne (by
                    have : y1 ∈ ({v0, y2} : Finset (Fin 6)) := he ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h1' | h2'
                    · exact h1'
                    · exact (hy12ne h2').elim)))
                exact (hdj (by simp : y2 ∈ ({y1, y2} : Finset (Fin 6))) (by simp)).elim
          rw [hw1_u2, Finset.pair_comm] at hMw1
          have hu2_nq1 : u2 ∉ S q1 := Finset.disjoint_left.mp (hM.2.1 q1 {u2, y1} hMw1) (by simp)
          exact hkill_y q0 q1 hq0_01 hq1_01 hM_q0_u2y2 hMw1 hu0_nq0 hu0_nq1 hu1_nq0 hu1_nq1 hu2_nq0 hu2_nq1
    have hX'Y'_univ : Nrem b ∪ Nrem a = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_union_of_disjoint hNab_disj.symm, hNrem_card b, hNrem_card a, hBd3 b hbB, hBd3 a haB, Finset.card_univ, Fintype.card_fin])
    obtain ⟨i0, hi0, i1, hi1, hi01⟩ := Finset.one_lt_card.mp (by omega : 1 < P0.card)
    have hP0_eq : P0 = {i0, i1} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hi0, Finset.singleton_subset_iff.mpr hi1⟩) (by rw [Finset.card_pair hi01, hP0_c])).symm
    obtain ⟨i2, hi2, i3, hi3, hi23⟩ := Finset.one_lt_card.mp (by omega : 1 < P1.card)
    have hP1_eq : P1 = {i2, i3} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hi2, Finset.singleton_subset_iff.mpr hi3⟩) (by rw [Finset.card_pair hi23, hP1_c])).symm
    have haX0 : a ∈ X0 := Finset.mem_filter.mpr ⟨haB, Subset.rfl⟩
    have hbY0 : b ∈ Y0 := Finset.mem_filter.mpr ⟨hbB, Subset.rfl⟩
    obtain ⟨a2, ha2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haX0]; omega : 0 < (X0.erase a).card)
    obtain ⟨b2, hb2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbY0]; omega : 0 < (Y0.erase b).card)
    have ha2X := (Finset.mem_erase.mp ha2e).2; have ha2ne := (Finset.mem_erase.mp ha2e).1
    have hb2Y := (Finset.mem_erase.mp hb2e).2; have hb2ne := (Finset.mem_erase.mp hb2e).1
    have ha2_inNb : a2 ∈ Nrem b := by
      have ha2_notNa : a2 ∉ Nrem a := fun h => hX0_ind a haX0 a2 ha2X ha2ne.symm ((hNrem_mem a a2).mp h).2
      exact (Finset.mem_union.mp (hX'Y'_univ.symm ▸ Finset.mem_univ a2)).resolve_right ha2_notNa
    have hb2_inNa : b2 ∈ Nrem a := by
      have hb2_notNb : b2 ∉ Nrem b := fun h => hY0_ind b hbY0 b2 hb2Y hb2ne.symm ((hNrem_mem b b2).mp h).2
      exact (Finset.mem_union.mp (hX'Y'_univ.symm ▸ Finset.mem_univ b2)).resolve_left hb2_notNb
    have ha_inNb : a ∈ Nrem b := (hNrem_mem b a).mpr ⟨hab, by rw [Finset.pair_comm]; exact heab⟩
    have hb_inNa : b ∈ Nrem a := (hNrem_mem a b).mpr ⟨hab.symm, heab⟩
    have hNb_sub : ({a, a2} : Finset (Fin 6)) ⊆ Nrem b := Finset.insert_subset_iff.mpr ⟨ha_inNb, Finset.singleton_subset_iff.mpr ha2_inNb⟩
    have hNa_sub : ({b, b2} : Finset (Fin 6)) ⊆ Nrem a := Finset.insert_subset_iff.mpr ⟨hb_inNa, Finset.singleton_subset_iff.mpr hb2_inNa⟩
    obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb_sub, hNrem_card b, hBd3 b hbB, Finset.card_pair ha2ne.symm]; decide : 0 < (Nrem b \ {a, a2}).card)
    obtain ⟨y3, hy3⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNa_sub, hNrem_card a, hBd3 a haB, Finset.card_pair hb2ne.symm]; decide : 0 < (Nrem a \ {b, b2}).card)
    have hx3Nb := (Finset.mem_sdiff.mp hx3).1; have hx3ne : x3 ≠ a ∧ x3 ≠ a2 := by simpa using (Finset.mem_sdiff.mp hx3).2
    have hy3Na := (Finset.mem_sdiff.mp hy3).1; have hy3ne : y3 ≠ b ∧ y3 ≠ b2 := by simpa using (Finset.mem_sdiff.mp hy3).2
    have hNb_eq : Nrem b = {a, a2, x3} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨ha_inNb, Finset.insert_subset_iff.mpr ⟨ha2_inNb, Finset.singleton_subset_iff.mpr hx3Nb⟩⟩)
      (by rw [Finset.card_insert_of_notMem (by simp [ha2ne.symm, hx3ne.1.symm]), Finset.card_pair hx3ne.2.symm, hNrem_card b, hBd3 b hbB])).symm
    have hNa_eq : Nrem a = {b, b2, y3} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hb_inNa, Finset.insert_subset_iff.mpr ⟨hb2_inNa, Finset.singleton_subset_iff.mpr hy3Na⟩⟩)
      (by rw [Finset.card_insert_of_notMem (by simp [hb2ne.symm, hy3ne.1.symm]), Finset.card_pair hy3ne.2.symm, hNrem_card a, hBd3 a haB])).symm
    by_cases hnsa2 : ¬ isSingleV a2
    · have hFa2 : Free a2 = P0 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp ha2X).2
        (by rw [hP0_c]; have := (hFree_ge a2).1 hnsa2; have := hBd3 a2 (Finset.mem_filter.mp ha2X).1; omega)
      exact hno_free_pair a a2 x3 b b2 y3 i0 i1 i2 i3
        ha2ne.symm hx3ne.1.symm hx3ne.2.symm hb2ne.symm hy3ne.1.symm hy3ne.2.symm
        (hNb_eq ▸ hNa_eq ▸ hNab_disj.symm) (hNb_eq ▸ hNa_eq ▸ hX'Y'_univ)
        hi01 hi23 (hP0_eq ▸ hP1_eq ▸ hP01_disj) (hP0_eq ▸ hP1_eq ▸ hP01_univ)
        hP0_eq (hFa2.trans hP0_eq) hP1_eq hNa_eq hNb_eq
        (htight_S2 a (hBd3 a haB) hnsa hP0_c)
        (htight_S2 a2 (hBd3 a2 (Finset.mem_filter.mp ha2X).1) hnsa2 (by rw [hFa2, hP0_c]))
        (htight_S2 b (hBd3 b hbB) hnsb hP1_c)
    · push Not at hnsa2
      have hnsb2 : ¬ isSingleV b2 := fun hb2s =>
        Finset.disjoint_left.mp hXY_disj ha2X ((hSingle_uniq a2 b2 hnsa2 hb2s) ▸ hb2Y)
      have hFb2 : Free b2 = P1 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hb2Y).2
        (by rw [hP1_c]; have := (hFree_ge b2).1 hnsb2; have := hBd3 b2 (Finset.mem_filter.mp hb2Y).1; omega)
      exact hno_free_pair b b2 y3 a a2 x3 i2 i3 i0 i1
        hb2ne.symm hy3ne.1.symm hy3ne.2.symm ha2ne.symm hx3ne.1.symm hx3ne.2.symm
        (hNa_eq ▸ hNb_eq ▸ hNab_disj) (by rw [Finset.union_comm]; exact hNb_eq ▸ hNa_eq ▸ hX'Y'_univ)
        hi23 hi01 (hP1_eq ▸ hP0_eq ▸ hP01_disj.symm) (by rw [Finset.union_comm]; exact hP0_eq ▸ hP1_eq ▸ hP01_univ)
        hP1_eq (hFb2.trans hP1_eq) hP0_eq hNb_eq hNa_eq
        (htight_S2 b (hBd3 b hbB) hnsb hP1_c)
        (htight_S2 b2 (hBd3 b2 (Finset.mem_filter.mp hb2Y).1) hnsb2 (by rw [hFb2, hP1_c]))
        (htight_S2 a (hBd3 a haB) hnsa hP0_c)
  -- Apply Fournier's Theorem (C = 3) to Erem!
  obtain ⟨c3_rem, hc3_rem⟩ := E19Fournier.fournier_edge_coloring Erem 3
    (fun e he => hH2 e (Finset.mem_sdiff.mp he).1) hd_le3 hforest
  -- Combine M 0..3 (colors 0..3) and c3_rem (colors 4..6)!
  refine ⟨fun e =>
    if hm : ∃ i : Fin 4, e.1 ∈ M i then Fin.castLE (by decide : 4 ≤ 7) hm.choose
    else ⟨4 + (c3_rem ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, by simpa [Finset.mem_biUnion] using hm⟩⟩).1, by omega⟩, ?_, ?_⟩
  · intro e1 e2 hne hmeet heq
    by_cases h1 : ∃ i : Fin 4, e1.1 ∈ M i <;> by_cases h2 : ∃ i : Fin 4, e2.1 ∈ M i
    · simp only [dif_pos h1, dif_pos h2] at heq
      have hi := Fin.castLE_injective (by decide : 4 ≤ 7) heq
      have hd := hM.2.2.1 h1.choose e1.1 h1.choose_spec e2.1 (hi ▸ h2.choose_spec) (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_iff_ne.mp hd _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
    · simp only [dif_pos h1, dif_neg h2] at heq
      have hv := Fin.val_eq_of_eq heq; simp only [Fin.val_castLE] at hv; have := h1.choose.2; omega
    · simp only [dif_neg h1, dif_pos h2] at heq
      have hv := Fin.val_eq_of_eq heq; simp only [Fin.val_castLE] at hv; have := h2.choose.2; omega
    · simp only [dif_neg h1, dif_neg h2] at heq
      have h1r : e1.1 ∈ Erem := Finset.mem_sdiff.mpr ⟨e1.2, by simpa [Finset.mem_biUnion] using h1⟩
      have h2r : e2.1 ∈ Erem := Finset.mem_sdiff.mpr ⟨e2.2, by simpa [Finset.mem_biUnion] using h2⟩
      have hv := Fin.val_eq_of_eq heq; simp only at hv
      exact hc3_rem ⟨e1.1, h1r⟩ ⟨e2.1, h2r⟩ (fun h => hne (Subtype.ext (congrArg (fun z : Erem => z.1) h))) hmeet (Fin.ext (by omega))
  · intro e i hci
    by_cases hm : ∃ j : Fin 4, e.1 ∈ M j
    · simp only [dif_pos hm, Fin.val_castLE] at hci
      have hji : hm.choose = i := Fin.ext hci
      exact hM.2.1 i e.1 (hji ▸ hm.choose_spec)
    · simp only [dif_neg hm] at hci; have := i.2; omega

/- ## Section 4: Pigeonhole `A-B` matching extension for degree-7 vertices of `B` -/

lemma extend_M_AB
    {A B : Finset (Fin 13)}
    (hA7 : A.card = 7) (hB6 : B.card = 6)
    (UsedA : Fin 7 → Finset (Fin 13))
    (hUsedA_sub : ∀ c, UsedA c ⊆ A)
    (hUsedA_le4 : ∀ c, (UsedA c).card ≤ 4)
    (FreeB : Fin 13 → Finset (Fin 7))
    (B7 : Finset (Fin 13)) (hB7_sub : B7 ⊆ B)
    (hFreeB_ge3 : ∀ b ∈ B7, 3 ≤ (FreeB b).card) :
    ∃ (col : Fin 13 → Fin 7) (ptA : Fin 13 → Fin 13),
      (∀ b ∈ B7, col b ∈ FreeB b ∧ ptA b ∈ A ∧ ptA b ∉ UsedA (col b)) ∧
      (∀ b1 ∈ B7, ∀ b2 ∈ B7, b1 ≠ b2 → col b1 = col b2 → ptA b1 ≠ ptA b2) := by
  suffices h : ∀ T ⊆ B7,
      ∃ (col : Fin 13 → Fin 7) (ptA : Fin 13 → Fin 13),
        (∀ b ∈ T, col b ∈ FreeB b ∧ ptA b ∈ A ∧ ptA b ∉ UsedA (col b)) ∧
        (∀ b1 ∈ T, ∀ b2 ∈ T, b1 ≠ b2 → col b1 = col b2 → ptA b1 ≠ ptA b2) ∧
        (∀ c : Fin 7, (T.filter fun b => col b = c).card ≤ 2) by
    obtain ⟨col, ptA, h1, h2, _⟩ := h B7 Subset.rfl
    exact ⟨col, ptA, h1, h2⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ => by simp⟩
  | @insert b T hbT ih =>
    intro hsub
    have hbB7 : b ∈ B7 := hsub (Finset.mem_insert_self b T)
    have hTB7 : T ⊆ B7 := (Finset.subset_insert b T).trans hsub
    obtain ⟨col, ptA, h1, h2, h3⟩ := ih hTB7
    have hT_le5 : T.card ≤ 5 := by
      have hle6 : (insert b T).card ≤ 6 := hB6 ▸ Finset.card_le_card (hsub.trans hB7_sub)
      rw [Finset.card_insert_of_notMem hbT] at hle6; omega
    -- Pigeonhole: some c ∈ FreeB b has (T.filter (col · = c)).card ≤ 1!
    have hex_c : ∃ c ∈ FreeB b, (T.filter fun x => col x = c).card ≤ 1 := by
      by_contra hall; push Not at hall
      have hge2 : ∀ c ∈ FreeB b, 2 ≤ (T.filter fun x => col x = c).card := fun c hc => hall c hc
      have hsum_ge : 6 ≤ ∑ c ∈ FreeB b, (T.filter fun x => col x = c).card := by
        calc 6 = 2 * 3 := by decide
          _ ≤ 2 * (FreeB b).card := Nat.mul_le_mul_left 2 (hFreeB_ge3 b hbB7)
          _ = ∑ _c ∈ FreeB b, 2 := by simp [mul_comm]
          _ ≤ ∑ c ∈ FreeB b, (T.filter fun x => col x = c).card := Finset.sum_le_sum hge2
      have hpw : (FreeB b : Set (Fin 7)).PairwiseDisjoint (fun c => T.filter fun x => col x = c) := by
        intro c1 _ c2 _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hsum_le : ∑ c ∈ FreeB b, (T.filter fun x => col x = c).card ≤ T.card := by
        rw [← Finset.card_biUnion hpw]
        exact Finset.card_le_card fun x hx => by
          obtain ⟨_, _, hxf⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxf).1
      omega
    obtain ⟨c0, hc0F, hc0_le1⟩ := hex_c
    -- Pick a0 ∈ (A \ UsedA c0) \ ((T.filter (col · = c0)).image ptA)!
    let PrevA := (T.filter fun x => col x = c0).image ptA
    have hPrevA_le1 : PrevA.card ≤ 1 := (Finset.card_image_le).trans hc0_le1
    have hAvail_pos : 0 < ((A \ UsedA c0) \ PrevA).card := by
      have h1' : 3 ≤ (A \ UsedA c0).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hUsedA_sub c0), hA7]
        have := hUsedA_le4 c0; omega
      have h2' : ((A \ UsedA c0) \ PrevA).card ≥ (A \ UsedA c0).card - PrevA.card := by
        rw [Finset.card_sdiff]
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := PrevA) (s₂ := A \ UsedA c0))
        omega
      omega
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hAvail_pos
    have ha0A : a0 ∈ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha0).1).1
    have ha0U : a0 ∉ UsedA c0 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha0).1).2
    have ha0P : a0 ∉ PrevA := (Finset.mem_sdiff.mp ha0).2
    let col' : Fin 13 → Fin 7 := fun x => if x = b then c0 else col x
    let ptA' : Fin 13 → Fin 13 := fun x => if x = b then a0 else ptA x
    refine ⟨col', ptA', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp only [col', ptA', ↓reduceIte]; exact ⟨hc0F, ha0A, ha0U⟩
      · have hxb : x ≠ b := fun h => hbT (h ▸ hxT)
        simp only [col', ptA', if_neg hxb]; exact h1 x hxT
    · intro x1 hx1 x2 hx2 hne hceq
      rcases Finset.mem_insert.mp hx1 with hx1b | hx1T <;> rcases Finset.mem_insert.mp hx2 with hx2b | hx2T
      · exact (hne (hx1b.trans hx2b.symm)).elim
      · have hx2nb : x2 ≠ b := fun h => hbT (h ▸ hx2T)
        rw [hx1b] at hceq ⊢
        simp only [col', ptA', ↓reduceIte, if_neg hx2nb] at hceq ⊢
        intro haeq
        exact ha0P (Finset.mem_image.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2T, hceq.symm⟩, haeq.symm⟩)
      · have hx1nb : x1 ≠ b := fun h => hbT (h ▸ hx1T)
        rw [hx2b] at hceq ⊢
        simp only [col', ptA', ↓reduceIte, if_neg hx1nb] at hceq ⊢
        intro haeq
        exact ha0P (Finset.mem_image.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1T, hceq⟩, haeq⟩)
      · have hx1nb : x1 ≠ b := fun h => hbT (h ▸ hx1T)
        have hx2nb : x2 ≠ b := fun h => hbT (h ▸ hx2T)
        simp only [col', ptA', if_neg hx1nb, if_neg hx2nb] at hceq ⊢
        exact h2 x1 hx1T x2 hx2T hne hceq
    · intro c
      have hT_eq : T.filter (fun x => col' x = c) = T.filter (fun x => col x = c) := by
        ext x; simp only [Finset.mem_filter, col']
        constructor <;> rintro ⟨hxT, hc⟩
        · have hxb : x ≠ b := fun h => hbT (h ▸ hxT)
          rw [if_neg hxb] at hc; exact ⟨hxT, hc⟩
        · have hxb : x ≠ b := fun h => hbT (h ▸ hxT)
          rw [if_neg hxb]; exact ⟨hxT, hc⟩
      by_cases hcc0 : c = c0
      · subst hcc0
        rw [Finset.filter_insert, if_pos (by simp [col']), Finset.card_insert_of_notMem (by simp [hbT]), hT_eq]
        omega
      · rw [Finset.filter_insert, if_neg (by simp [col', Ne.symm hcc0]), hT_eq]
        exact h3 c

/- ## Section 5: Konig bipartite 6-edge-coloring by Kempe alternating swap -/

set_option maxHeartbeats 800000 in
lemma konig_bipartite_edge_coloring
    {A B : Finset (Fin 13)} (hAB : Disjoint A B)
    (E : Finset (Finset (Fin 13)))
    (hE : ∀ e ∈ E, ∃ a ∈ A, ∃ b ∈ B, e = {a, b})
    (hdeg : ∀ v : Fin 13, (E.filter fun e => v ∈ e).card ≤ 6) :
    ∃ c : E → Fin 6, ∀ e1 e2 : E, e1 ≠ e2 → (e1.1 ∩ e2.1).Nonempty → c e1 ≠ c e2 := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim, fun e => (Finset.notMem_empty _ e.2).elim⟩
  | @insert e0 E' he0E' ih =>
    have hE' : ∀ e ∈ E', ∃ a ∈ A, ∃ b ∈ B, e = {a, b} := fun e he => hE e (Finset.mem_insert_of_mem he)
    have hdeg' : ∀ v : Fin 13, (E'.filter fun e => v ∈ e).card ≤ 6 := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 E'))).trans (hdeg v)
    obtain ⟨c, hc⟩ := ih hE' hdeg'
    obtain ⟨a0, ha0A, b0, hb0B, he0_eq⟩ := hE e0 (Finset.mem_insert_self e0 E')
    have hab0 : a0 ≠ b0 := fun h => Finset.disjoint_left.mp hAB ha0A (h ▸ hb0B)
    let used : Fin 13 → Finset (Fin 6) := fun v => (E'.attach.filter fun e => v ∈ e.1).image c
    have hused_mem : ∀ v col, col ∈ used v ↔ ∃ e : E', v ∈ e.1 ∧ c e = col := by
      intro v col; simp only [used, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    have hused_le5 : ∀ v ∈ e0, (used v).card ≤ 5 := by
      intro v hv
      have h1 : (used v).card ≤ (E'.attach.filter fun e => v ∈ e.1).card := Finset.card_image_le
      have h2 : (E'.attach.filter fun e => v ∈ e.1).card = (E'.filter fun e => v ∈ e).card := by
        refine Finset.card_bij (fun e _ => e.1) (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      have h3 : ((insert e0 E').filter fun e => v ∈ e).card = (E'.filter fun e => v ∈ e).card + 1 := by
        rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem (by simp [he0E'])]
      have h4 := hdeg v; omega
    have hex_free : ∀ v ∈ e0, ∃ col : Fin 6, col ∉ used v := by
      intro v hv
      have hpos : 0 < (Finset.univ \ used v).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have := hused_le5 v hv; omega
      obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
      exact ⟨col, (Finset.mem_sdiff.mp hcol).2⟩
    obtain ⟨c1, hc1a0⟩ := hex_free a0 (he0_eq ▸ by simp)
    obtain ⟨c2, hc2b0⟩ := hex_free b0 (he0_eq ▸ by simp)
    by_cases hc1b0 : c1 ∉ used b0
    · -- Direct coloring: assign c1 to e0!
      refine ⟨fun e => if h : e.1 = e0 then c1 else c ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left h⟩, ?_⟩
      intro e1 e2 hne hmeet heq
      dsimp only at heq
      by_cases h1 : e1.1 = e0 <;> by_cases h2 : e2.1 = e0
      · exact hne (Subtype.ext (h1.trans h2.symm))
      · rw [dif_pos h1, dif_neg h2] at heq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ e0 := h1 ▸ (Finset.mem_inter.mp hz).1
        have hz2 : z ∈ e2.1 := (Finset.mem_inter.mp hz).2
        rw [he0_eq] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with h | h
        · rw [h] at hz2; exact hc1a0 ((hused_mem a0 c1).mpr ⟨⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩, hz2, heq.symm⟩)
        · rw [h] at hz2; exact hc1b0 ((hused_mem b0 c1).mpr ⟨⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩, hz2, heq.symm⟩)
      · rw [dif_neg h1, dif_pos h2] at heq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ e1.1 := (Finset.mem_inter.mp hz).1
        have hz2 : z ∈ e0 := h2 ▸ (Finset.mem_inter.mp hz).2
        rw [he0_eq] at hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h | h
        · rw [h] at hz1; exact hc1a0 ((hused_mem a0 c1).mpr ⟨⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩, hz1, heq⟩)
        · rw [h] at hz1; exact hc1b0 ((hused_mem b0 c1).mpr ⟨⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩, hz1, heq⟩)
      · rw [dif_neg h1, dif_neg h2] at heq
        exact hc ⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩ ⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩
          (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) hmeet heq
    · push Not at hc1b0
      have hc12 : c1 ≠ c2 := fun h => hc2b0 (h ▸ hc1b0)
      -- Kempe (c1, c2) subgraph G12 on Fin 13!
      let G12 : SimpleGraph (Fin 13) :=
        { Adj := fun u v => u ≠ v ∧ ∃ e : E', (c e = c1 ∨ c e = c2) ∧ u ∈ e.1 ∧ v ∈ e.1
          symm := ⟨fun _ _ ⟨hne, e, hcol, hu, hv⟩ => ⟨hne.symm, e, hcol, hv, hu⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
      -- Every edge e : E' connects a vertex in A and a vertex in B!
      have hedge_opp : ∀ e : E', ∀ u v, u ≠ v → u ∈ e.1 → v ∈ e.1 → ¬ (u ∈ A ↔ v ∈ A) := by
        intro e u v huv hu hv
        obtain ⟨a, haA, b, hbB, heq⟩ := hE' e.1 e.2
        rw [heq] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have hbnotA : b ∉ A := Finset.disjoint_right.mp hAB hbB
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · intro h; exact hbnotA (h.mp haA)
        · intro h; exact hbnotA (h.mpr haA)
        · exact (huv rfl).elim
      let other : Fin 6 → Fin 6 := fun fc => if fc = c1 then c2 else c1
      -- Alternating path invariant: along any path in G12 starting with color fc ∈ {c1, c2},
      -- same-side endpoints have `other fc ∈ used v`, opposite-side endpoints have `fc ∈ used v`!
      have hpath_end : ∀ {u v : Fin 13} (p : G12.Walk u v), p.IsPath → u ≠ v →
          ∀ fc : Fin 6, (fc = c1 ∨ fc = c2) →
          (∀ (w : Fin 13) (h : G12.Adj u w) (q : G12.Walk w v), p = SimpleGraph.Walk.cons h q →
            ∃ e : E', c e = fc ∧ u ∈ e.1 ∧ w ∈ e.1) →
          ((u ∈ A ↔ v ∈ A) → other fc ∈ used v) ∧ (¬ (u ∈ A ↔ v ∈ A) → fc ∈ used v) := by
        intro u v p
        induction p with
        | nil => intro _ hne; exact (hne rfl).elim
        | @cons u w v h q ihp =>
          intro hp _ fc hfc hfirst
          obtain ⟨e1, hce1, hu1, hw1⟩ := hfirst w h q rfl
          have huw : u ≠ w := h.1
          have hopp : ¬ (u ∈ A ↔ w ∈ A) := hedge_opp e1 u w huw hu1 hw1
          by_cases hwv : w = v
          · subst hwv
            refine ⟨fun hiff => (hopp hiff).elim, fun _ => (hused_mem w fc).mpr ⟨e1, hw1, hce1⟩⟩
          · have hqpath : q.IsPath := hp.of_cons
            have hunotq : u ∉ q.support := by
              have hnd := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            have hofc : other fc = c1 ∨ other fc = c2 := by
              rcases hfc with rfl | rfl
              · exact Or.inr (by simp [other])
              · exact Or.inl (by simp [other, Ne.symm hc12])
            have hfirst_q : ∀ (z : Fin 13) (h2 : G12.Adj w z) (q2 : G12.Walk z v),
                q = SimpleGraph.Walk.cons h2 q2 → ∃ e : E', c e = other fc ∧ w ∈ e.1 ∧ z ∈ e.1 := by
              intro z h2 q2 hqeq
              obtain ⟨hwz, e2, hce2, hw2, hz2⟩ := h2
              have hne_col : c e2 ≠ fc := by
                intro hceq
                have he12 : e2 = e1 := by
                  by_contra hne'
                  exact hc e2 e1 hne' ⟨w, Finset.mem_inter.mpr ⟨hw2, hw1⟩⟩ (hceq.trans hce1.symm)
                -- Then z ∈ e1.1 = {u, w} and z ≠ w -> z = u -> u ∈ q.support!
                obtain ⟨a, _, b, _, he1eq⟩ := hE' e1.1 e1.2
                have hz_e1 : z ∈ e1.1 := he12 ▸ hz2
                have hzu : z = u := by
                  rw [he1eq] at hu1 hw1 hz_e1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hw1 hz_e1
                  rcases hu1 with h1 | h1 <;> rcases hw1 with h2 | h2 <;> rcases hz_e1 with h3 | h3 <;>
                    first
                    | exact h3.trans h1.symm
                    | exact (huw (h1.trans h2.symm)).elim
                    | exact (hwz (h2.trans h3.symm)).elim
                subst hzu
                have : z ∈ q.support := by
                  rw [hqeq, SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem w (SimpleGraph.Walk.start_mem_support q2)
                exact hunotq this
              refine ⟨e2, ?_, hw2, hz2⟩
              rcases hfc with rfl | rfl <;> rcases hce2 with h1' | h2'
              · exact (hne_col h1').elim
              · simp [other, h2']
              · simp [other, Ne.symm hc12, h1']
              · exact (hne_col h2').elim
            have hres := ihp hqpath hwv (other fc) hofc hfirst_q
            have hoother : other (other fc) = fc := by
              rcases hfc with rfl | rfl <;> simp [other, Ne.symm hc12]
            rw [hoother] at hres
            refine ⟨fun hiff => hres.2 (fun hiff2 => hopp (hiff.trans hiff2.symm)),
                    fun hniff => hres.1 (by by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> by_cases hv : v ∈ A <;> simp_all)⟩
      -- Therefore b0 cannot reach a0 in G12!
      have hnot_reach : ¬ G12.Reachable b0 a0 := by
        intro hreach
        obtain ⟨p⟩ := hreach
        let tp := p.toPath
        have hfirst_b0 : ∀ (w : Fin 13) (h : G12.Adj b0 w) (q : G12.Walk w a0),
            tp.1 = SimpleGraph.Walk.cons h q → ∃ e : E', c e = c1 ∧ b0 ∈ e.1 ∧ w ∈ e.1 := by
          intro w h _ _
          obtain ⟨_, e, hce, hb, hw⟩ := h
          rcases hce with h1' | h2'
          · exact ⟨e, h1', hb, hw⟩
          · exact (hc2b0 ((hused_mem b0 c2).mpr ⟨e, hb, h2'⟩)).elim
        have hres := hpath_end tp.1 tp.2 hab0.symm c1 (Or.inl rfl) hfirst_b0
        have hb0notA : b0 ∉ A := Finset.disjoint_right.mp hAB hb0B
        exact hc1a0 (hres.2 (fun h => hb0notA (h.mpr ha0A)))
      -- Swap c1 <-> c2 on all edges in E' incident to Comp = {v | G12.Reachable b0 v}!
      let inComp : E' → Prop := fun e => ∃ v ∈ e.1, G12.Reachable b0 v
      have hswap_both : ∀ e : E', (c e = c1 ∨ c e = c2) →
          (∀ u ∈ e.1, G12.Reachable b0 u ↔ inComp e) := by
        intro e hcol u hu
        constructor
        · intro hr; exact ⟨u, hu, hr⟩
        · rintro ⟨v, hv, hrv⟩
          by_cases huv : u = v
          · exact huv ▸ hrv
          · exact hrv.trans (SimpleGraph.Adj.reachable ⟨Ne.symm huv, e, hcol, hv, hu⟩)
      let c' : E' → Fin 6 := fun e =>
        if inComp e then (if c e = c1 then c2 else if c e = c2 then c1 else c e) else c e
      -- Check c' is a proper coloring of E'!
      have hc'_prop : ∀ e1 e2 : E', e1 ≠ e2 → (e1.1 ∩ e2.1).Nonempty → c' e1 ≠ c' e2 := by
        intro e1 e2 hne hmeet heq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 := (Finset.mem_inter.mp hz).1; have hz2 := (Finset.mem_inter.mp hz).2
        have hcolne : c e1 ≠ c e2 := hc e1 e2 hne ⟨z, hz⟩
        dsimp only [c'] at heq
        by_cases h1 : inComp e1 <;> by_cases h2 : inComp e2
        · rw [if_pos h1, if_pos h2] at heq
          have hsw_inj : ∀ x y : Fin 6,
              (if x = c1 then c2 else if x = c2 then c1 else x) =
              (if y = c1 then c2 else if y = c2 then c1 else y) → x = y := by
            intro x y hxy
            by_cases hx1 : x = c1
            · rw [if_pos hx1] at hxy
              by_cases hy1 : y = c1
              · exact hx1.trans hy1.symm
              · rw [if_neg hy1] at hxy
                by_cases hy2 : y = c2
                · rw [if_pos hy2] at hxy; exact (hc12 hxy.symm).elim
                · rw [if_neg hy2] at hxy; exact (hy2 hxy.symm).elim
            · rw [if_neg hx1] at hxy
              by_cases hx2 : x = c2
              · rw [if_pos hx2] at hxy
                by_cases hy1 : y = c1
                · rw [if_pos hy1] at hxy; exact (hc12 hxy).elim
                · rw [if_neg hy1] at hxy
                  by_cases hy2 : y = c2
                  · exact hx2.trans hy2.symm
                  · rw [if_neg hy2] at hxy; exact (hy1 hxy.symm).elim
              · rw [if_neg hx2] at hxy
                by_cases hy1 : y = c1
                · rw [if_pos hy1] at hxy; exact (hx2 hxy).elim
                · rw [if_neg hy1] at hxy
                  by_cases hy2 : y = c2
                  · rw [if_pos hy2] at hxy; exact (hx1 hxy).elim
                  · rw [if_neg hy2] at hxy; exact hxy
          exact hcolne (hsw_inj (c e1) (c e2) heq)
        · rw [if_pos h1, if_neg h2] at heq
          by_cases a1 : c e1 = c1
          · rw [if_pos a1] at heq
            have hrz : G12.Reachable b0 z := (hswap_both e1 (Or.inl a1) z hz1).mpr h1
            exact h2 ⟨z, hz2, hrz⟩
          · by_cases a2 : c e1 = c2
            · rw [if_neg a1, if_pos a2] at heq
              have hrz : G12.Reachable b0 z := (hswap_both e1 (Or.inr a2) z hz1).mpr h1
              exact h2 ⟨z, hz2, hrz⟩
            · rw [if_neg a1, if_neg a2] at heq; exact hcolne heq
        · rw [if_neg h1, if_pos h2] at heq
          by_cases b1 : c e2 = c1
          · rw [if_pos b1] at heq
            have hrz : G12.Reachable b0 z := (hswap_both e2 (Or.inl b1) z hz2).mpr h2
            exact h1 ⟨z, hz1, hrz⟩
          · by_cases b2 : c e2 = c2
            · rw [if_neg b1, if_pos b2] at heq
              have hrz : G12.Reachable b0 z := (hswap_both e2 (Or.inr b2) z hz2).mpr h2
              exact h1 ⟨z, hz1, hrz⟩
            · rw [if_neg b1, if_neg b2] at heq; exact hcolne heq
        · rw [if_neg h1, if_neg h2] at heq; exact hcolne heq
      -- Check neither a0 nor b0 has a c1-edge under c'!
      have hc'_no_a0 : ∀ e : E', a0 ∈ e.1 → c' e ≠ c1 := by
        intro e ha0e hce
        dsimp only [c'] at hce
        by_cases hi : inComp e
        · rw [if_pos hi] at hce
          by_cases h1 : c e = c1
          · rw [if_pos h1] at hce; exact hc12 hce.symm
          · by_cases h2 : c e = c2
            · exact hnot_reach ((hswap_both e (Or.inr h2) a0 ha0e).mpr hi)
            · rw [if_neg h1, if_neg h2] at hce; exact h1 hce
        · rw [if_neg hi] at hce
          exact hc1a0 ((hused_mem a0 c1).mpr ⟨e, ha0e, hce⟩)
      have hc'_no_b0 : ∀ e : E', b0 ∈ e.1 → c' e ≠ c1 := by
        intro e hb0e hce
        have hi : inComp e := ⟨b0, hb0e, SimpleGraph.Reachable.refl b0⟩
        dsimp only [c'] at hce; rw [if_pos hi] at hce
        by_cases h1 : c e = c1
        · rw [if_pos h1] at hce; exact hc12 hce.symm
        · by_cases h2 : c e = c2
          · exact hc2b0 ((hused_mem b0 c2).mpr ⟨e, hb0e, h2⟩)
          · rw [if_neg h1, if_neg h2] at hce; exact h1 hce
      -- Assign c1 to e0 and c' to E'!
      refine ⟨fun e => if h : e.1 = e0 then c1 else c' ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left h⟩, ?_⟩
      intro e1 e2 hne hmeet heq
      dsimp only at heq
      by_cases h1 : e1.1 = e0 <;> by_cases h2 : e2.1 = e0
      · exact hne (Subtype.ext (h1.trans h2.symm))
      · rw [dif_pos h1, dif_neg h2] at heq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ e0 := h1 ▸ (Finset.mem_inter.mp hz).1
        have hz2 : z ∈ e2.1 := (Finset.mem_inter.mp hz).2
        rw [he0_eq] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with h | h
        · rw [h] at hz2; exact hc'_no_a0 ⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩ hz2 heq.symm
        · rw [h] at hz2; exact hc'_no_b0 ⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩ hz2 heq.symm
      · rw [dif_neg h1, dif_pos h2] at heq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ e1.1 := (Finset.mem_inter.mp hz).1
        have hz2 : z ∈ e0 := h2 ▸ (Finset.mem_inter.mp hz).2
        rw [he0_eq] at hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h | h
        · rw [h] at hz1; exact hc'_no_a0 ⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩ hz1 heq
        · rw [h] at hz1; exact hc'_no_b0 ⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩ hz1 heq
      · rw [dif_neg h1, dif_neg h2] at heq
        exact hc'_prop ⟨e1.1, (Finset.mem_insert.mp e1.2).resolve_left h1⟩ ⟨e2.1, (Finset.mem_insert.mp e2.2).resolve_left h2⟩
          (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) hmeet heq

end E19N13H4H2H2

/- ## Section 6: Final assembly (`OMA.solution`) -/

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro L hsize hlin hcov h55 _ _ hle5 hsupp ⟨F, hFL3, hF7, hFcl⟩
  open scoped Classical in
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun b => b.card = 2
  have hL3_ge : ∀ a ∈ L3, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have hL3_le5 : ∀ a ∈ L3, a.card ≤ 5 := fun a ha => hle5 a (Finset.mem_filter.mp ha).1
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hcost := E19N13H4H2H2.cost_bound L hsize hlin hcov h55
  -- Step 1: Fano structure on A (card 7), B = univ \ A (card 6)
  obtain ⟨A, hA7, hBA3, hdA3, hcovA, hEA1, hF4_le1, _hFle4, hExt_t1, hExt_le4⟩ :=
    E19N13H4H2H2.fano_structure hFL3 hL3_ge hL3_le5 hL3_lin hcost hsupp hF7 hFcl
  set B : Finset (Fin 13) := Finset.univ \ A
  have hB6 : B.card = 6 := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA7]
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  -- Every pair inside A is covered by F ⊆ L3, so NO edge of L2 is contained in A!
  have hL2_notA : ∀ e ∈ L2, ¬ e ⊆ A := by
    intro e he hsub
    have heL := (Finset.mem_filter.mp he).1; have he2 := (Finset.mem_filter.mp he).2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
    obtain ⟨X, hXF, huX, hvX⟩ := hcovA u (hsub hu) v (hsub hv) huv
    have hXL : X ∈ L := (Finset.mem_filter.mp (hFL3 hXF)).1
    have hX3 : 3 ≤ X.card := (Finset.mem_filter.mp (hFL3 hXF)).2
    have hne : e ≠ X := fun h => by rw [h] at he2; omega
    have h2 : 2 ≤ (e ∩ X).card := (Finset.card_pair huv).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hu, huX⟩, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv, hvX⟩)⟩)
    have := hlin e heL X hXL hne; omega
  -- Step 2: Proper 7-coloring c3 of L3 with 3 pure colors (4, 5, 6) disjoint from B
  obtain ⟨c3, hc3_prop, hc3_pure, hc3_oneB, hc3_sing1, hc3_A4⟩ :=
    E19N13H4H2H2.exists_7col_three_pure hFL3 hF7 hL3_ge hBA3 hdA3 hEA1 hF4_le1 hExt_t1 hExt_le4
  -- Step 3: Color G2B = {e ∈ L2 | e ⊆ B} with Fin 7 using color_G2_B!
  set G2B := L2.filter fun e => e ⊆ B
  set G2AB := L2.filter fun e => ¬ e ⊆ B
  have hG2AB_mem : ∀ e ∈ G2AB, ∃ a ∈ A, ∃ b ∈ B, e = {a, b} := by
    intro e he
    have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hnotB := (Finset.mem_filter.mp he).2
    have hnotA := hL2_notA e (Finset.mem_filter.mp he).1
    obtain ⟨a, hae, hanotB⟩ := Finset.not_subset.mp hnotB
    obtain ⟨b, hbe, hbnotA⟩ := Finset.not_subset.mp hnotA
    have haA : a ∈ A := by by_contra h; exact hanotB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩)
    have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnotA⟩
    have hab : a ≠ b := fun h => hbnotA (h ▸ haA)
    have heq : e = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hae, Finset.singleton_subset_iff.mpr hbe⟩)
      (by rw [Finset.card_pair hab, he2])).symm
    exact ⟨a, haA, b, hbB, heq⟩
  let eB : B ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB6])
  let SB13 : Fin 4 → Finset (Fin 13) := fun i =>
    (L3.attach.filter fun X => c3 X = Fin.castLE (by decide : 4 ≤ 7) i).biUnion (fun X => X.1 \ A)
  let S6 : Fin 4 → Finset (Fin 6) := fun i =>
    Finset.univ.filter fun u => (eB.symm u).1 ∈ SB13 i
  have hS6_mem : ∀ i u, u ∈ S6 i ↔ (eB.symm u).1 ∈ SB13 i := fun i u => by simp [S6]
  have hSB13_subB : ∀ i, SB13 i ⊆ B := fun i v hv => by
    obtain ⟨X, _, hvX⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvX).2⟩
  have hS6_card : ∀ i, (S6 i).card = (SB13 i).card := fun i =>
    Finset.card_bij (fun u _ => (eB.symm u).1)
      (fun u hu => (hS6_mem i u).mp hu)
      (fun _ _ _ _ h => eB.symm.injective (Subtype.ext h))
      (fun v hv => ⟨eB ⟨v, hSB13_subB i hv⟩, by simp [hS6_mem, hv], by simp⟩)
  -- Each SB13 i comes from <= 1 block X ∈ L3 of color i!
  have hSB13_block : ∀ i, SB13 i = ∅ ∨ ∃ X : L3, c3 X = Fin.castLE (by decide : 4 ≤ 7) i ∧ SB13 i = X.1 \ A := by
    intro i
    by_cases hne : (SB13 i).Nonempty
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨X0, hX0f, hvX0⟩ := Finset.mem_biUnion.mp hv
      have hX0c := (Finset.mem_filter.mp hX0f).2
      refine Or.inr ⟨X0, hX0c, Finset.Subset.antisymm ?_ (fun w hw => Finset.mem_biUnion.mpr ⟨X0, hX0f, hw⟩)⟩
      intro w hw
      obtain ⟨X1, hX1f, hwX1⟩ := Finset.mem_biUnion.mp hw
      have hX1c := (Finset.mem_filter.mp hX1f).2
      have hX01 : X1 = X0 := by
        by_contra hneX
        have hsub : ({X0, X1} : Finset L3) ⊆ L3.attach.filter fun X => c3 X = Fin.castLE (by decide : 4 ≤ 7) i ∧ (X.1 \ A).Nonempty :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX0c, ⟨v, hvX0⟩⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX1c, ⟨w, hwX1⟩⟩)⟩
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hneX)] at h2
        have := hc3_oneB (Fin.castLE (by decide : 4 ≤ 7) i); omega
      exact hX01 ▸ hwX1
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hS6_lin : ∀ i j : Fin 4, i ≠ j → (S6 i ∩ S6 j).card ≤ 1 := by
    intro i j hij
    have hle : (S6 i ∩ S6 j).card ≤ (SB13 i ∩ SB13 j).card := by
      refine Finset.card_le_card_of_injOn (fun u => (eB.symm u).1)
        (fun u hu => Finset.mem_inter.mpr ⟨(hS6_mem i u).mp (Finset.mem_inter.mp hu).1, (hS6_mem j u).mp (Finset.mem_inter.mp hu).2⟩)
        (fun _ _ _ _ h => eB.symm.injective (Subtype.ext h))
    refine hle.trans ?_
    rcases hSB13_block i with hi0 | ⟨Xi, hXic, hXieq⟩
    · rw [hi0, Finset.empty_inter]; simp
    · rcases hSB13_block j with hj0 | ⟨Xj, hXjc, hXjeq⟩
      · rw [hj0, Finset.inter_empty]; simp
      · have hXne : Xi.1 ≠ Xj.1 := fun h => hij (Fin.castLE_injective (by decide : 4 ≤ 7) (hXic.symm.trans ((congrArg c3 (Subtype.ext h)).trans hXjc)))
        rw [hXieq, hXjeq]
        exact (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans
          (hL3_lin Xi.1 Xi.2 Xj.1 Xj.2 hXne)
  have hS6_cov : ∀ u : Fin 6, ∃ i : Fin 4, u ∈ S6 i := by
    intro u
    have hvU : (eB.symm u).1 ∈ L3.biUnion id := by
      have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
      rw [hUeq]; exact Finset.mem_univ _
    obtain ⟨X, hXL3, hvX⟩ := Finset.mem_biUnion.mp hvU
    have hlt4 : (c3 ⟨X, hXL3⟩).1 < 4 := by
      by_contra hge4; push Not at hge4
      exact Finset.disjoint_left.mp (hc3_pure (c3 ⟨X, hXL3⟩) hge4 ⟨X, hXL3⟩ rfl) hvX (eB.symm u).2
    refine ⟨⟨(c3 ⟨X, hXL3⟩).1, hlt4⟩, (hS6_mem _ u).mpr ?_⟩
    exact Finset.mem_biUnion.mpr ⟨⟨X, hXL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.ext rfl⟩,
      Finset.mem_sdiff.mpr ⟨hvX, (Finset.mem_sdiff.mp (eB.symm u).2).2⟩⟩
  have hS6_sing : (Finset.univ.filter fun i : Fin 4 => (S6 i).card = 1).card ≤ 1 := by
    have hle : (Finset.univ.filter fun i : Fin 4 => (S6 i).card = 1).card ≤
        (Finset.univ.filter fun c : Fin 7 => ((L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 \ A)).card = 1).card := by
      refine Finset.card_le_card_of_injOn (Fin.castLE (by decide : 4 ≤ 7))
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hS6_card i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Fin.castLE_injective (by decide : 4 ≤ 7) h)
    exact hle.trans hc3_sing1
  let mapB : Finset (Fin 13) → Finset (Fin 6) := fun e => Finset.univ.filter fun u => (eB.symm u).1 ∈ e
  let H6 : Finset (Finset (Fin 6)) := G2B.image mapB
  have hmapB_card : ∀ e ∈ G2B, (mapB e).card = 2 := by
    intro e he
    have heB : e ⊆ B := (Finset.mem_filter.mp he).2
    have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hbij : (mapB e).card = e.card :=
      Finset.card_bij (fun u _ => (eB.symm u).1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => eB.symm.injective (Subtype.ext h))
        (fun v hv => ⟨eB ⟨v, heB hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩, by simp⟩)
    rw [hbij, he2]
  have hH6_noS : ∀ f ∈ H6, ∀ i : Fin 4, ¬ f ⊆ S6 i := by
    intro f hf i hsub
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp hf
    have heB : e ⊆ B := (Finset.mem_filter.mp heG).2
    have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heG).1).2
    have heL : e ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp heG).1).1
    have he_sub : e ⊆ SB13 i := fun v hv => by
      have hu : eB ⟨v, heB hv⟩ ∈ mapB e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩
      have := (hS6_mem i _).mp (hsub hu); simpa using this
    rcases hSB13_block i with hi0 | ⟨X, _, hXeq⟩
    · rw [hi0] at he_sub; have := Finset.card_le_card he_sub; rw [he2] at this; simp at this
    · rw [hXeq] at he_sub
      have hXL : X.1 ∈ L := (Finset.mem_filter.mp X.2).1
      have hX3 : 3 ≤ X.1.card := (Finset.mem_filter.mp X.2).2
      have hne : e ≠ X.1 := fun h => by rw [h] at he2; omega
      have hsubX : e ⊆ e ∩ X.1 := Finset.subset_inter Finset.Subset.rfl (he_sub.trans Finset.sdiff_subset)
      have h2 := Finset.card_le_card hsubX; rw [he2] at h2
      have := hlin e heL X.1 hXL hne; omega
  obtain ⟨cB6, hcB6_prop, hcB6_disj⟩ := E19N13H4H2H2.color_G2_B S6 hS6_lin hS6_cov hS6_sing H6
    (fun f hf => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf; exact hmapB_card e he) hH6_noS
  let cB : G2B → Fin 7 := fun e => cB6 ⟨mapB e.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
  have hmapB_inj : ∀ e1 e2 : G2B, mapB e1.1 = mapB e2.1 → e1 = e2 := by
    intro e1 e2 heq; apply Subtype.ext; ext v
    have h1B := (Finset.mem_filter.mp e1.2).2; have h2B := (Finset.mem_filter.mp e2.2).2
    constructor <;> intro hv
    · have := Finset.ext_iff.mp heq (eB ⟨v, h1B hv⟩)
      have hm : eB ⟨v, h1B hv⟩ ∈ mapB e1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩
      simpa using (Finset.mem_filter.mp (this.mp hm)).2
    · have := Finset.ext_iff.mp heq (eB ⟨v, h2B hv⟩)
      have hm : eB ⟨v, h2B hv⟩ ∈ mapB e2.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩
      simpa using (Finset.mem_filter.mp (this.mpr hm)).2
  have hcB_prop : ∀ e1 e2 : G2B, e1 ≠ e2 → (e1.1 ∩ e2.1).Nonempty → cB e1 ≠ cB e2 := by
    intro e1 e2 hne ⟨v, hv⟩
    have hv1 := (Finset.mem_inter.mp hv).1; have hv2 := (Finset.mem_inter.mp hv).2
    have hvB : v ∈ B := (Finset.mem_filter.mp e1.2).2 hv1
    exact hcB6_prop ⟨mapB e1.1, Finset.mem_image.mpr ⟨e1.1, e1.2, rfl⟩⟩
      ⟨mapB e2.1, Finset.mem_image.mpr ⟨e2.1, e2.2, rfl⟩⟩
      (fun h => hne (hmapB_inj e1 e2 (congrArg (fun z : H6 => z.1) h)))
      ⟨eB ⟨v, hvB⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv1]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv2]⟩⟩⟩
  have hcB_disj_L3 : ∀ e : G2B, ∀ X : L3, cB e = c3 X → Disjoint e.1 X.1 := by
    intro e X hceq
    rw [Finset.disjoint_left]; intro v hve hvX
    have hvB : v ∈ B := (Finset.mem_filter.mp e.2).2 hve
    have hlt4 : (c3 X).1 < 4 := by
      by_contra hge4; push Not at hge4
      exact Finset.disjoint_left.mp (hc3_pure (c3 X) hge4 X rfl) hvX hvB
    let i : Fin 4 := ⟨(c3 X).1, hlt4⟩
    have hd6 := hcB6_disj ⟨mapB e.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩ i (congrArg Fin.val hceq)
    have hu1 : eB ⟨v, hvB⟩ ∈ mapB e.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hve]⟩
    have hu2 : eB ⟨v, hvB⟩ ∈ S6 i := (hS6_mem i _).mpr (by
      simp only [Equiv.symm_apply_apply]
      exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.ext rfl⟩,
        Finset.mem_sdiff.mpr ⟨hvX, (Finset.mem_sdiff.mp hvB).2⟩⟩)
    exact Finset.disjoint_left.mp hd6 hu1 hu2
  -- Step 4: Extend colors 0..6 with one A-B edge for every b ∈ B7 = {b ∈ B | deg_AB b = 7}!
  let UsedA : Fin 7 → Finset (Fin 13) := fun c =>
    (L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 ∩ A)
  let UsedB : Fin 7 → Finset (Fin 13) := fun c =>
    (L3.attach.filter fun X => c3 X = c).biUnion (fun X => X.1 \ A) ∪
    (G2B.attach.filter fun e => cB e = c).biUnion (fun e => e.1)
  let FreeB : Fin 13 → Finset (Fin 7) := fun b => Finset.univ.filter fun c => b ∉ UsedB c
  let B7 : Finset (Fin 13) := B.filter fun b => (G2AB.filter fun e => b ∈ e).card = 7
  have hB7_allA : ∀ b ∈ B7, ∀ a ∈ A, ({a, b} : Finset (Fin 13)) ∈ G2AB := by
    intro b hb a haA
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hdeg7 : (G2AB.filter fun e => b ∈ e).card = 7 := (Finset.mem_filter.mp hb).2
    -- Map each e ∈ G2AB with b ∈ e to its unique A-vertex!
    let Apts := (G2AB.filter fun e => b ∈ e).biUnion (fun e => e ∩ A)
    have hApts_sub : Apts ⊆ A := fun x hx => by obtain ⟨_, _, hxA⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxA).2
    have hpw : ((G2AB.filter fun e => b ∈ e) : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A) := by
      intro e1 h1 e2 h2 hne; change Disjoint (e1 ∩ A) (e2 ∩ A)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
      have hxb : x ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (h ▸ (Finset.mem_inter.mp hx1).2)
      have h2c : 2 ≤ (e1 ∩ e2).card := (Finset.card_pair hxb).symm ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hb1, hb2⟩)⟩)
      have := hlin e1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
        e2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1 hne
      omega
    have hApts_card : Apts.card = 7 := by
      rw [Finset.card_biUnion hpw]
      calc ∑ e ∈ G2AB.filter (fun e => b ∈ e), (e ∩ A).card = ∑ _e ∈ G2AB.filter (fun e => b ∈ e), 1 :=
            Finset.sum_congr rfl fun e he => by
              obtain ⟨a', ha'A, b', hb'B, heq⟩ := hG2AB_mem e (Finset.mem_filter.mp he).1
              have hia : e ∩ A = {a'} := by
                ext x; rw [heq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hxA⟩
                  · rfl
                  · exact ((Finset.mem_sdiff.mp hb'B).2 hxA).elim
                · rintro rfl; exact ⟨Or.inl rfl, ha'A⟩
              rw [hia, Finset.card_singleton]
        _ = 7 := by simp [hdeg7]
    have hApts_eq : Apts = A := Finset.eq_of_subset_of_card_le hApts_sub (by rw [hApts_card, hA7])
    obtain ⟨e, hef, hae⟩ := Finset.mem_biUnion.mp (hApts_eq.symm ▸ haA)
    have hbe := (Finset.mem_filter.mp hef).2
    have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hef).1).1).2
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (h ▸ haA)
    have heq : ({a, b} : Finset (Fin 13)) = e := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hae).1, Finset.singleton_subset_iff.mpr hbe⟩)
      (by rw [Finset.card_pair hab, he2])
    exact heq.symm ▸ (Finset.mem_filter.mp hef).1
  have hFreeB_ge3 : ∀ b ∈ B7, 3 ≤ (FreeB b).card := by
    intro b hb
    have hbB := (Finset.mem_filter.mp hb).1; have hdeg7 := (Finset.mem_filter.mp hb).2
    -- Every L3 block through b is disjoint from A (since all {a, b} are in L2!), so lies in B and has |X|-1 >= 2!
    have hdeg_eq := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov b
    have hL2_split : (L2.filter fun e => b ∈ e).card = 7 + (G2B.filter fun e => b ∈ e).card := by
      have hd : Disjoint (G2AB.filter fun e => b ∈ e) (G2B.filter fun e => b ∈ e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hu : (G2AB.filter fun e => b ∈ e) ∪ (G2B.filter fun e => b ∈ e) = L2.filter fun e => b ∈ e := by
        ext e; simp only [G2AB, G2B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨⟨he, _⟩, hb⟩ | ⟨⟨he, _⟩, hb⟩) <;> exact ⟨he, hb⟩
        · rintro ⟨he, hb⟩; by_cases hB : e ⊆ B
          · exact Or.inr ⟨⟨he, hB⟩, hb⟩
          · exact Or.inl ⟨⟨he, hB⟩, hb⟩
      rw [← hu, Finset.card_union_of_disjoint hd, hdeg7]
    let k3 := (L3.filter fun X => b ∈ X).card
    have hk3_ge1 : 1 ≤ k3 := by
      have hvU : b ∈ L3.biUnion id := by
        have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
        rw [hUeq]; exact Finset.mem_univ _
      obtain ⟨X, hXL3, hbX⟩ := Finset.mem_biUnion.mp hvU
      exact Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨hXL3, hbX⟩⟩
    have hsum_ge : 2 * k3 ≤ ∑ X ∈ L3.filter (fun X => b ∈ X), (X.card - 1) := by
      calc 2 * k3 = ∑ _X ∈ L3.filter (fun X => b ∈ X), 2 := by simp [k3, mul_comm]
        _ ≤ ∑ X ∈ L3.filter (fun X => b ∈ X), (X.card - 1) := Finset.sum_le_sum fun X hX => by
            have := hL3_ge X (Finset.mem_filter.mp hX).1; omega
    have hsum_le4 : k3 + (G2B.filter fun e => b ∈ e).card ≤ 4 := by
      change (L2.filter fun e => b ∈ e).card + ∑ X ∈ L3.filter (fun X => b ∈ X), (X.card - 1) = 12 at hdeg_eq
      omega
    -- Colors c where b ∈ UsedB c come from either an X ∈ L3 (b ∈ X) or an e ∈ G2B (b ∈ e)!
    let Cused := Finset.univ.filter fun c : Fin 7 => b ∈ UsedB c
    have hCused_sub : Cused ⊆ (L3.attach.filter fun X => b ∈ X.1).image c3 ∪
        (G2B.attach.filter fun e => b ∈ e.1).image cB := by
      intro c hc
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hc).2 with h1 | h2
      · obtain ⟨X, hXf, hbX⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp hbX).1⟩, (Finset.mem_filter.mp hXf).2⟩)
      · obtain ⟨e, hef, hbe⟩ := Finset.mem_biUnion.mp h2
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hbe⟩, (Finset.mem_filter.mp hef).2⟩)
    have hcard_L3 : (L3.attach.filter fun X => b ∈ X.1).card = k3 :=
      Finset.card_bij (fun X _ => X.1) (fun X hX => Finset.mem_filter.mpr ⟨X.2, (Finset.mem_filter.mp hX).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun X hX => ⟨⟨X, (Finset.mem_filter.mp hX).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hX).2⟩, rfl⟩)
    have hcard_G2B : (G2B.attach.filter fun e => b ∈ e.1).card = (G2B.filter fun e => b ∈ e).card :=
      Finset.card_bij (fun e _ => e.1) (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    have hCused_le4 : Cused.card ≤ 4 :=
      (Finset.card_le_card hCused_sub).trans ((Finset.card_union_le _ _).trans
        (by have h1 := Finset.card_image_le (f := c3) (s := L3.attach.filter fun X => b ∈ X.1)
            have h2 := Finset.card_image_le (f := cB) (s := G2B.attach.filter fun e => b ∈ e.1)
            omega))
    have hcompl : (FreeB b).card + Cused.card = 7 := by
      have hd : Disjoint (FreeB b) Cused := by
        rw [Finset.disjoint_left]; intro c h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu : FreeB b ∪ Cused = Finset.univ := by
        ext c; simp only [FreeB, Cused, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (em (b ∈ UsedB c)).symm
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨colAB, ptA, hAB1, hAB2⟩ := E19N13H4H2H2.extend_M_AB hA7 hB6 UsedA
    (fun c v hv => by obtain ⟨_, _, hvA⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hvA).2)
    hc3_A4 FreeB B7 (Finset.filter_subset _ B) hFreeB_ge3
  -- Define M_AB = {{ptA b, b} | b ∈ B7} ⊆ G2AB!
  let M_AB : Finset (Finset (Fin 13)) := B7.image fun b => {ptA b, b}
  have hMAB_sub : M_AB ⊆ G2AB := by
    intro e he; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    exact hB7_allA b hb (ptA b) (hAB1 b hb).2.1
  have hMAB_uniq : ∀ b1 ∈ B7, ∀ b2 ∈ B7, ({ptA b1, b1} : Finset (Fin 13)) = {ptA b2, b2} → b1 = b2 := by
    intro b1 hb1 b2 hb2 heq
    have hb1B := (Finset.mem_filter.mp hb1).1
    have hm : b1 ∈ ({ptA b2, b2} : Finset (Fin 13)) := heq ▸ by simp
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact ((Finset.mem_sdiff.mp hb1B).2 (h1 ▸ (hAB1 b2 hb2).2.1)).elim
    · exact Finset.mem_singleton.mp h2
  -- Step 5: Color RemAB = G2AB \ M_AB (bipartite, max deg <= 6!) with Fin 6 (colors 7..12)!
  let RemAB := G2AB \ M_AB
  have hRemAB_deg : ∀ v : Fin 13, (RemAB.filter fun e => v ∈ e).card ≤ 6 := by
    intro v
    by_cases hvA : v ∈ A
    · -- Every a ∈ A lies in 3 Fano lines (each has |X| - 1 >= 2), so deg_L2(a) <= 12 - 6 = 6!
      have hdeg_eq := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
      have hsum6 : 6 ≤ ∑ X ∈ L3.filter (fun X => v ∈ X), (X.card - 1) := by
        have hFsub : F.filter (fun X => v ∈ X) ⊆ L3.filter (fun X => v ∈ X) := Finset.filter_subset_filter _ hFL3
        calc 6 = 2 * 3 := by decide
          _ = 2 * (F.filter fun X => v ∈ X).card := by rw [hdA3 v hvA]
          _ = ∑ _X ∈ F.filter (fun X => v ∈ X), 2 := by simp [mul_comm]
          _ ≤ ∑ X ∈ F.filter (fun X => v ∈ X), (X.card - 1) := Finset.sum_le_sum fun X hX => by
              have := hL3_ge X (hFL3 (Finset.mem_filter.mp hX).1); omega
          _ ≤ ∑ X ∈ L3.filter (fun X => v ∈ X), (X.card - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun _ _ _ => Nat.zero_le _)
      have hle_L2 : (RemAB.filter fun e => v ∈ e).card ≤ (L2.filter fun e => v ∈ e).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset.trans (Finset.filter_subset _ L2)))
      change (L2.filter fun e => v ∈ e).card + ∑ X ∈ L3.filter (fun X => v ∈ X), (X.card - 1) = 12 at hdeg_eq
      omega
    · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      -- Every b ∈ B has deg_{G2AB}(b) <= |A| = 7; if == 7, then b ∈ B7 so {ptA b, b} ∈ M_AB is removed!
      have hdeg_le7 : (G2AB.filter fun e => v ∈ e).card ≤ 7 := by
        have hinj : (G2AB.filter fun e => v ∈ e).card ≤ A.card := by
          refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ G2AB then (hG2AB_mem e h).choose else v)
            (fun e he => by
              have heG := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
              dsimp only; rw [dif_pos heG, Finset.mem_coe]; exact (hG2AB_mem e heG).choose_spec.1)
            (fun e1 h1 e2 h2 heq => by
              have he1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1; have he2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
              have hv1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2; have hv2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
              dsimp only at heq; rw [dif_pos he1, dif_pos he2] at heq
              have ha1A := (hG2AB_mem e1 he1).choose_spec.1
              obtain ⟨b1, hb1B, he1eq⟩ := (hG2AB_mem e1 he1).choose_spec.2
              obtain ⟨b2, hb2B, he2eq⟩ := (hG2AB_mem e2 he2).choose_spec.2
              have hv_b1 : v = b1 := by
                rw [he1eq] at hv1; rcases Finset.mem_insert.mp hv1 with h' | h'
                · exact (hvA (h' ▸ ha1A)).elim
                · exact Finset.mem_singleton.mp h'
              have hv_b2 : v = b2 := by
                rw [he2eq] at hv2; rcases Finset.mem_insert.mp hv2 with h' | h'
                · exact (hvA (h' ▸ (hG2AB_mem e2 he2).choose_spec.1)).elim
                · exact Finset.mem_singleton.mp h'
              rw [he1eq, he2eq, heq, ← hv_b1, ← hv_b2])
        rw [hA7] at hinj; exact hinj
      by_cases h7 : (G2AB.filter fun e => v ∈ e).card = 7
      · have hvB7 : v ∈ B7 := Finset.mem_filter.mpr ⟨hvB, h7⟩
        have hsub : RemAB.filter (fun e => v ∈ e) ⊆ (G2AB.filter fun e => v ∈ e).erase {ptA v, v} := fun e he => by
          have heR := (Finset.mem_filter.mp he).1; have hve := (Finset.mem_filter.mp he).2
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp heR).2 (h ▸ Finset.mem_image.mpr ⟨v, hvB7, rfl⟩),
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heR).1, hve⟩⟩
        have hin : ({ptA v, v} : Finset (Fin 13)) ∈ G2AB.filter (fun e => v ∈ e) :=
          Finset.mem_filter.mpr ⟨hB7_allA v hvB7 (ptA v) (hAB1 v hvB7).2.1, by simp⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hin, h7] at hle; exact hle
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (by omega)
  obtain ⟨cRem, hcRem_prop⟩ := E19N13H4H2H2.konig_bipartite_edge_coloring hAB_disj RemAB
    (fun e he => hG2AB_mem e (Finset.mem_sdiff.mp he).1) hRemAB_deg
  -- Step 6: Combine L3 (c3), G2B (cB), M_AB (colAB), and RemAB (7 + cRem) into L → Fin 13!
  have hpart : ∀ e ∈ L, e ∈ L3 ∨ e ∈ G2B ∨ e ∈ M_AB ∨ e ∈ RemAB := by
    intro e he
    by_cases h3 : 3 ≤ e.card
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, h3⟩)
    · have h2 : e.card = 2 := by have := hsize e he; omega
      have he2 : e ∈ L2 := Finset.mem_filter.mpr ⟨he, h2⟩
      by_cases hB : e ⊆ B
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨he2, hB⟩))
      · have heAB : e ∈ G2AB := Finset.mem_filter.mpr ⟨he2, hB⟩
        by_cases hM : e ∈ M_AB
        · exact Or.inr (Or.inr (Or.inl hM))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨heAB, hM⟩)))
  let colL : L → Fin 13 := fun e =>
    if h3 : e.1 ∈ L3 then Fin.castLE (by decide : 7 ≤ 13) (c3 ⟨e.1, h3⟩)
    else if hB : e.1 ∈ G2B then Fin.castLE (by decide : 7 ≤ 13) (cB ⟨e.1, hB⟩)
    else if hM : e.1 ∈ M_AB then Fin.castLE (by decide : 7 ≤ 13) (colAB (Finset.mem_image.mp hM).choose)
    else
      have hR : e.1 ∈ RemAB := by
        rcases hpart e.1 e.2 with h | h | h | h
        · exact (h3 h).elim
        · exact (hB h).elim
        · exact (hM h).elim
        · exact h
      ⟨7 + (cRem ⟨e.1, hR⟩).1, by omega⟩
  -- Helper: check M_AB color conflicts with L3, G2B, M_AB
  have hMAB_disj_L3 : ∀ (e : L) (hM : e.1 ∈ M_AB) (X : L3),
      colAB (Finset.mem_image.mp hM).choose = c3 X → Disjoint e.1 X.1 := by
    intro e hM X hceq
    set b := (Finset.mem_image.mp hM).choose
    have hbB7 : b ∈ B7 := (Finset.mem_image.mp hM).choose_spec.1
    have heq : ({ptA b, b} : Finset (Fin 13)) = e.1 := (Finset.mem_image.mp hM).choose_spec.2
    rw [← heq, Finset.disjoint_left]; intro z hz hzX
    rcases Finset.mem_insert.mp hz with rfl | hb'
    · exact (hAB1 b hbB7).2.2 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hceq.symm⟩,
        Finset.mem_inter.mpr ⟨hzX, (hAB1 b hbB7).2.1⟩⟩)
    · rw [Finset.mem_singleton.mp hb'] at hzX
      have hbnotA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbB7).1).2
      exact (Finset.mem_filter.mp (hAB1 b hbB7).1).2
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hceq.symm⟩,
          Finset.mem_sdiff.mpr ⟨hzX, hbnotA⟩⟩))
  have hMAB_disj_G2B : ∀ (e : L) (hM : e.1 ∈ M_AB) (f : G2B),
      colAB (Finset.mem_image.mp hM).choose = cB f → Disjoint e.1 f.1 := by
    intro e hM f hceq
    set b := (Finset.mem_image.mp hM).choose
    have hbB7 : b ∈ B7 := (Finset.mem_image.mp hM).choose_spec.1
    have heq : ({ptA b, b} : Finset (Fin 13)) = e.1 := (Finset.mem_image.mp hM).choose_spec.2
    rw [← heq, Finset.disjoint_left]; intro z hz hzf
    rcases Finset.mem_insert.mp hz with rfl | hb'
    · exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp f.2).2 hzf)).2 (hAB1 b hbB7).2.1
    · rw [Finset.mem_singleton.mp hb'] at hzf
      exact (Finset.mem_filter.mp (hAB1 b hbB7).1).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hceq.symm⟩, hzf⟩))
  refine ⟨colL, fun X Y hne hmeet heq => ?_⟩
  have hlt7_ne : ∀ (a : Fin 7) (b : Fin 6), Fin.castLE (by decide : 7 ≤ 13) a ≠ ⟨7 + b.1, by omega⟩ := by
    intro a b h; have hv := Fin.val_eq_of_eq h; simp only [Fin.val_castLE] at hv; have := a.2; omega
  dsimp only [colL] at heq
  by_cases hX3 : X.1 ∈ L3
  · rw [dif_pos hX3] at heq
    by_cases hY3 : Y.1 ∈ L3
    · rw [dif_pos hY3] at heq
      exact hc3_prop ⟨X.1, hX3⟩ ⟨Y.1, hY3⟩ (fun h => hne (Subtype.ext (congrArg (fun z : L3 => z.1) h))) hmeet
        (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
    · rw [dif_neg hY3] at heq
      by_cases hYB : Y.1 ∈ G2B
      · rw [dif_pos hYB] at heq
        have hd := hcB_disj_L3 ⟨Y.1, hYB⟩ ⟨X.1, hX3⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq).symm
        exact Finset.disjoint_left.mp hd.symm (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
      · rw [dif_neg hYB] at heq
        by_cases hYM : Y.1 ∈ M_AB
        · rw [dif_pos hYM] at heq
          have hd := hMAB_disj_L3 Y hYM ⟨X.1, hX3⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq).symm
          exact Finset.disjoint_left.mp hd.symm (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
        · rw [dif_neg hYM] at heq; exact hlt7_ne _ _ heq
  · rw [dif_neg hX3] at heq
    by_cases hXB : X.1 ∈ G2B
    · rw [dif_pos hXB] at heq
      by_cases hY3 : Y.1 ∈ L3
      · rw [dif_pos hY3] at heq
        have hd := hcB_disj_L3 ⟨X.1, hXB⟩ ⟨Y.1, hY3⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
      · rw [dif_neg hY3] at heq
        by_cases hYB : Y.1 ∈ G2B
        · rw [dif_pos hYB] at heq
          exact hcB_prop ⟨X.1, hXB⟩ ⟨Y.1, hYB⟩ (fun h => hne (Subtype.ext (congrArg (fun z : G2B => z.1) h))) hmeet
            (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
        · rw [dif_neg hYB] at heq
          by_cases hYM : Y.1 ∈ M_AB
          · rw [dif_pos hYM] at heq
            have hd := hMAB_disj_G2B Y hYM ⟨X.1, hXB⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq).symm
            exact Finset.disjoint_left.mp hd.symm (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
          · rw [dif_neg hYM] at heq; exact hlt7_ne _ _ heq
    · rw [dif_neg hXB] at heq
      by_cases hXM : X.1 ∈ M_AB
      · rw [dif_pos hXM] at heq
        by_cases hY3 : Y.1 ∈ L3
        · rw [dif_pos hY3] at heq
          have hd := hMAB_disj_L3 X hXM ⟨Y.1, hY3⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
          exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
        · rw [dif_neg hY3] at heq
          by_cases hYB : Y.1 ∈ G2B
          · rw [dif_pos hYB] at heq
            have hd := hMAB_disj_G2B X hXM ⟨Y.1, hYB⟩ (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
            exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hmeet.choose_spec).1 (Finset.mem_inter.mp hmeet.choose_spec).2
          · rw [dif_neg hYB] at heq
            by_cases hYM : Y.1 ∈ M_AB
            · rw [dif_pos hYM] at heq
              set b1 := (Finset.mem_image.mp hXM).choose
              set b2 := (Finset.mem_image.mp hYM).choose
              have hb1 := (Finset.mem_image.mp hXM).choose_spec.1
              have hb2 := (Finset.mem_image.mp hYM).choose_spec.1
              have hXeq := (Finset.mem_image.mp hXM).choose_spec.2
              have hYeq := (Finset.mem_image.mp hYM).choose_spec.2
              have hb12 : b1 ≠ b2 := fun h => hne (Subtype.ext (hXeq.symm.trans ((by rw [h] : ({ptA b1, b1} : Finset (Fin 13)) = {ptA b2, b2}).trans hYeq)))
              have hpa : ptA b1 ≠ ptA b2 := hAB2 b1 hb1 b2 hb2 hb12 (Fin.castLE_injective (by decide : 7 ≤ 13) heq)
              obtain ⟨z, hz⟩ := hmeet
              have hz1 : z ∈ ({ptA b1, b1} : Finset (Fin 13)) := hXeq.symm ▸ (Finset.mem_inter.mp hz).1
              have hz2 : z ∈ ({ptA b2, b2} : Finset (Fin 13)) := hYeq.symm ▸ (Finset.mem_inter.mp hz).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              rcases hz1 with h0 | h0 <;> rcases hz2 with h1' | h2'
              · exact hpa (h0.symm.trans h1')
              · have hmem : b2 ∈ A := by rw [← h2', h0]; exact (hAB1 b1 hb1).2.1
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).2 hmem
              · have hmem : b1 ∈ A := by rw [← h0, h1']; exact (hAB1 b2 hb2).2.1
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1).1).2 hmem
              · exact hb12 (h0.symm.trans h2')
            · rw [dif_neg hYM] at heq; exact hlt7_ne _ _ heq
      · rw [dif_neg hXM] at heq
        by_cases hY3 : Y.1 ∈ L3
        · rw [dif_pos hY3] at heq; exact hlt7_ne _ _ heq.symm
        · rw [dif_neg hY3] at heq
          by_cases hYB : Y.1 ∈ G2B
          · rw [dif_pos hYB] at heq; exact hlt7_ne _ _ heq.symm
          · rw [dif_neg hYB] at heq
            by_cases hYM : Y.1 ∈ M_AB
            · rw [dif_pos hYM] at heq; exact hlt7_ne _ _ heq.symm
            · rw [dif_neg hYM] at heq
              have hXR : X.1 ∈ RemAB := by
                rcases hpart X.1 X.2 with h | h | h | h
                · exact (hX3 h).elim
                · exact (hXB h).elim
                · exact (hXM h).elim
                · exact h
              have hYR : Y.1 ∈ RemAB := by
                rcases hpart Y.1 Y.2 with h | h | h | h
                · exact (hY3 h).elim
                · exact (hYB h).elim
                · exact (hYM h).elim
                · exact h
              have hv := Fin.val_eq_of_eq heq; simp only at hv
              exact hcRem_prop ⟨X.1, hXR⟩ ⟨Y.1, hYR⟩ (fun h => hne (Subtype.ext (congrArg (fun z : RemAB => z.1) h))) hmeet (Fin.ext (by omega))
