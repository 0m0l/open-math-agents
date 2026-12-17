import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R3_H2_R1
import Mathlib

-- Credit: @longvvy
/-!
# Proof of `Erdos101.erdos_101.R3.H2.R7.H2.R3.H2.R1.H1`

For each `p ∈ W`, its two witness secants `M₀ p ≠ M₁ p` through `p` are disjoint from `W`
at their anchor endpoints (`Disjoint W B`), forcing the four anchor endpoints of `p` to be
pairwise distinct. For each four-point line `L` of `W`, choose four distinct points `pts L i`
on `L` (`i : Fin 4`), giving sixteen anchors. Any anchor collision between distinct points
`pts L i₁ ≠ pts L i₂` yields a triple `(x, y₁, y₂) ∈ B × B × B` whose two secants uniquely
recover `pts L i₁`, `pts L i₂` (by `Disjoint (w p) (w q)`) and hence `L`, bounding collision
lines by `B.card ^ 3`. On the remaining collision-free lines, averaging over uniform random
four-colorings `B → Fin 4` retains at least a `4⁻¹⁶` fraction in `linesWithPointsFor 4 V`.
-/

namespace Erdos101R3H2R7H1Proof

open EuclideanGeometry
open scoped Classical BigOperators

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt_eq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hfilt_eq]
    exact four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp htwo
  have hpU := Finset.mem_filter.mp hp
  have hqU := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpU.1, q, hqU.1, hpq, line_through hL hpU.2 hqU.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

private lemma filter_coloring_card {β : Type} [Fintype β] [DecidableEq β]
    (s : Finset β) (t : β → Fin 4) :
    4 ^ s.card * (Finset.univ.filter (fun χ : β → Fin 4 => ∀ b ∈ s, χ b = t b)).card =
      Fintype.card (β → Fin 4) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have hsplit : (Finset.univ.filter (fun χ : β → Fin 4 => ∀ b ∈ s, χ b = t b)).card =
        ∑ c : Fin 4, (Finset.univ.filter (fun χ : β → Fin 4 =>
          (∀ b ∈ s, χ b = t b) ∧ χ x = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext χ
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun h => ⟨χ x, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      · intro c₁ _ c₂ _ hne
        apply Finset.disjoint_left.mpr
        intro χ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hfiber : ∀ c : Fin 4,
        (Finset.univ.filter (fun χ : β → Fin 4 => (∀ b ∈ s, χ b = t b) ∧ χ x = c)).card =
        (Finset.univ.filter (fun χ : β → Fin 4 => ∀ b ∈ insert x s, χ b = t b)).card := by
      intro c
      refine Finset.card_bij (fun χ _ => Function.update χ x (t x)) ?_ ?_ ?_
      · intro χ hχ
        have h1 := (Finset.mem_filter.mp hχ).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · have hbx : b ≠ x := fun h => hx (h ▸ hb)
          rw [Function.update_of_ne hbx]
          exact h1 b hb
      · intro χ₁ hχ₁ χ₂ hχ₂ heq
        funext b
        by_cases hbx : b = x
        · subst hbx
          exact (Finset.mem_filter.mp hχ₁).2.2.trans (Finset.mem_filter.mp hχ₂).2.2.symm
        · simpa [Function.update_of_ne hbx] using congrFun heq b
      · intro χ hχ
        refine ⟨Function.update χ x c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_, ?_⟩, ?_⟩
        · have hbx : b ≠ x := fun h => hx (h ▸ hb)
          rw [Function.update_of_ne hbx]
          exact (Finset.mem_filter.mp hχ).2 b (Finset.mem_insert_of_mem hb)
        · simp
        · funext b
          by_cases hbx : b = x
          · subst hbx
            simpa using ((Finset.mem_filter.mp hχ).2 b (Finset.mem_insert_self b s)).symm
          · simp [Function.update_of_ne hbx]
    rw [Finset.sum_congr rfl (fun c _ => hfiber c), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsplit
    rw [mul_left_comm, ← hsplit]
    exact ih

private lemma coloring_count_fixed {β : Type} [Fintype β] [DecidableEq β] {ι : Type} [Fintype ι]
    (g : ι → β) (hg : Function.Injective g) (target : ι → Fin 4) :
    4 ^ Fintype.card ι *
      (Finset.univ.filter (fun χ : β → Fin 4 => ∀ i, χ (g i) = target i)).card =
      Fintype.card (β → Fin 4) := by
  let s : Finset β := Finset.univ.image g
  have hscard : s.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ]
  let t : β → Fin 4 := fun b =>
    if h : ∃ i, g i = b then target h.choose else 0
  have ht : ∀ i, t (g i) = target i := by
    intro i
    have hex : ∃ j, g j = g i := ⟨i, rfl⟩
    have hc : hex.choose = i := hg hex.choose_spec
    simp [t, dif_pos hex, hc]
  have hfilt : Finset.univ.filter (fun χ : β → Fin 4 => ∀ i, χ (g i) = target i) =
      Finset.univ.filter (fun χ : β → Fin 4 => ∀ b ∈ s, χ b = t b) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      rw [h i, ht i]
    · intro h i
      rw [h (g i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ht i]
  rw [← hscard, hfilt]
  exact filter_coloring_card s t

private lemma avg_coloring_good {B W : Finset ℝ²}
    (a b d e : ℝ² → ℝ²)
    (ha : ∀ p ∈ W, a p ∈ B) (hb : ∀ p ∈ W, b p ∈ B)
    (hd : ∀ p ∈ W, d p ∈ B) (he : ∀ p ∈ W, e p ∈ B)
    (pts : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
    (Agood : Finset (AffineSubspace ℝ ℝ²))
    (hAgood : ∀ L ∈ Agood,
      L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      Function.Injective (pts L) ∧
      (∀ i : Fin 4, pts L i ∈ W ∧ pts L i ∈ L) ∧
      Function.Injective (fun ij : Fin 4 × Fin 4 =>
        match ij.2 with
        | 0 => a (pts L ij.1)
        | 1 => b (pts L ij.1)
        | 2 => d (pts L ij.1)
        | 3 => e (pts L ij.1))) :
    ∃ χ : ↥B → Fin 4,
      let colOf : ℝ² → Fin 4 := fun z => if hz : z ∈ B then χ ⟨z, hz⟩ else 0
      let V := W.filter (fun p =>
        colOf (a p) = 0 ∧ colOf (b p) = 1 ∧ colOf (d p) = 2 ∧ colOf (e p) = 3)
      Agood.card ≤ 4 ^ 16 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
  classical
  let colOf : (↥B → Fin 4) → ℝ² → Fin 4 := fun χ z => if hz : z ∈ B then χ ⟨z, hz⟩ else 0
  let goodV : (↥B → Fin 4) → Finset ℝ² := fun χ =>
    W.filter (fun p =>
      colOf χ (a p) = 0 ∧ colOf χ (b p) = 1 ∧ colOf χ (d p) = 2 ∧ colOf χ (e p) = 3)
  have hL_le : ∀ L ∈ Agood, Fintype.card (↥B → Fin 4) ≤
      4 ^ 16 * (Finset.univ.filter (fun χ : ↥B → Fin 4 =>
        L ∈ linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²))).card := by
    intro L hL
    obtain ⟨hL4, hpts_inj, hpts_mem, hfinj⟩ := hAgood L hL
    let ancP : ℝ² → Fin 4 → ℝ² := fun p j => match j with
      | 0 => a p
      | 1 => b p
      | 2 => d p
      | 3 => e p
    have hancB : ∀ p ∈ W, ∀ j : Fin 4, ancP p j ∈ B := by
      intro p hp j
      fin_cases j
      · exact ha p hp
      · exact hb p hp
      · exact hd p hp
      · exact he p hp
    let g : Fin 4 × Fin 4 → ↥B := fun ij =>
      ⟨ancP (pts L ij.1) ij.2, hancB _ (hpts_mem ij.1).1 ij.2⟩
    have hg : Function.Injective g := fun x y h => hfinj (congrArg Subtype.val h)
    have hc := (coloring_count_fixed g hg Prod.snd).symm
    rw [show Fintype.card (Fin 4 × Fin 4) = 16 by decide] at hc
    refine hc.le.trans (Nat.mul_le_mul_left (4 ^ 16) (Finset.card_le_card ?_))
    intro χ hχ
    have hχ' := (Finset.mem_filter.mp hχ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine line_mem_four_of_subset (Finset.filter_subset _ _) hL4 ?_
    have himg : Finset.univ.image (pts L) = W.filter (fun p => p ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr (hpts_mem i)
      · rw [four_points hL4, Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
    intro p hp
    rw [← himg] at hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨(hpts_mem i).1, ?_⟩
    have h0 := hχ' (i, 0)
    have h1 := hχ' (i, 1)
    have h2 := hχ' (i, 2)
    have h3 := hχ' (i, 3)
    dsimp [g, ancP] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [colOf, dif_pos (ha _ (hpts_mem i).1)] using h0
    · simpa [colOf, dif_pos (hb _ (hpts_mem i).1)] using h1
    · simpa [colOf, dif_pos (hd _ (hpts_mem i).1)] using h2
    · simpa [colOf, dif_pos (he _ (hpts_mem i).1)] using h3
  have h_sum_ge : Agood.card * Fintype.card (↥B → Fin 4) ≤
      4 ^ 16 * ∑ χ : ↥B → Fin 4,
        (linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²)).ncard := by
    calc Agood.card * Fintype.card (↥B → Fin 4)
        = ∑ _L ∈ Agood, Fintype.card (↥B → Fin 4) := by simp
      _ ≤ ∑ L ∈ Agood, 4 ^ 16 * (Finset.univ.filter (fun χ : ↥B → Fin 4 =>
            L ∈ linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²))).card :=
          Finset.sum_le_sum hL_le
      _ = 4 ^ 16 * ∑ L ∈ Agood, (Finset.univ.filter (fun χ : ↥B → Fin 4 =>
            L ∈ linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²))).card := by
          rw [Finset.mul_sum]
      _ = 4 ^ 16 * ∑ χ : ↥B → Fin 4, (Agood.filter (fun L =>
            L ∈ linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²))).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (fun L (χ : ↥B → Fin 4) => L ∈ linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²))
      _ ≤ 4 ^ 16 * ∑ χ : ↥B → Fin 4,
            (linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²)).ncard := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun χ _ => ?_)
          rw [Set.ncard_eq_toFinset_card _ (four_lines_finite (goodV χ))]
          exact Finset.card_le_card fun L hL =>
            (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hL).2
  by_contra! hlt
  have hsum_lt : 4 ^ 16 * ∑ χ : ↥B → Fin 4,
        (linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²)).ncard <
      Agood.card * Fintype.card (↥B → Fin 4) := by
    rw [Finset.mul_sum]
    calc ∑ χ : ↥B → Fin 4,
          4 ^ 16 * (linesWithPointsFor 4 ((goodV χ : Finset ℝ²) : Set ℝ²)).ncard
        < ∑ _χ : ↥B → Fin 4, Agood.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun χ _ => Nat.lt_of_not_ge (hlt χ))
      _ = Agood.card * Fintype.card (↥B → Fin 4) := by simp [mul_comm]
  exact (not_lt_of_ge h_sum_ge) hsum_lt

theorem erdos_101_r3_h2_r7_h2_r3_h2_r1_h1 :
    OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3_H2_R1.H1 := by
  classical
  refine ⟨4 ^ 16, by positivity, ?_⟩
  intro B W hWB w hw hdisj
  let A : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite W).toFinset
  have hA_card : (linesWithPointsFor 4 (W : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite W)
  have hW_mem : ∀ p ∈ W, ∃ a ∈ B, ∃ b ∈ B, ∃ d ∈ B, ∃ e ∈ B,
      a ≠ b ∧ d ≠ e ∧ line[ℝ, a, b] ∈ w p ∧ line[ℝ, d, e] ∈ w p ∧
      line[ℝ, a, b] ≠ line[ℝ, d, e] := by
    intro p hp
    obtain ⟨hcard2, hmem⟩ := hw p hp
    obtain ⟨M₀, hM₀, M₁, hM₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (w p).card)
    obtain ⟨_, a, ha, b, hb, hab, rfl⟩ := hmem M₀ hM₀
    obtain ⟨_, d, hd, e, he, hde, rfl⟩ := hmem M₁ hM₁
    exact ⟨a, ha, b, hb, d, hd, e, he, hab, hde, hM₀, hM₁, hne⟩
  choose! a ha b hb d hd e he hab hde hM₀ hM₁ hneM using hW_mem
  let anc : ℝ² → Fin 4 → ℝ² := fun p j => match j with
    | 0 => a p
    | 1 => b p
    | 2 => d p
    | 3 => e p
  have hanc_memB : ∀ p ∈ W, ∀ j : Fin 4, anc p j ∈ B := by
    intro p hp j
    fin_cases j
    · exact ha p hp
    · exact hb p hp
    · exact hd p hp
    · exact he p hp
  let mate : ℝ² → Fin 4 → ℝ² := fun p j => match j with
    | 0 => b p
    | 1 => a p
    | 2 => e p
    | 3 => d p
  have hanc_line : ∀ p ∈ W, ∀ j : Fin 4,
      line[ℝ, anc p j, mate p j] ∈ w p := by
    intro p hp j
    fin_cases j
    · dsimp [anc, mate]; exact hM₀ p hp
    · dsimp [anc, mate]; rw [Set.pair_comm]; exact hM₀ p hp
    · dsimp [anc, mate]; exact hM₁ p hp
    · dsimp [anc, mate]; rw [Set.pair_comm]; exact hM₁ p hp
  have hanc_inj : ∀ p ∈ W, Function.Injective (anc p) := by
    intro p hp j k heq
    have hM0_p : p ∈ line[ℝ, a p, b p] := ((hw p hp).2 _ (hM₀ p hp)).1
    have hM1_p : p ∈ line[ℝ, d p, e p] := ((hw p hp).2 _ (hM₁ p hp)).1
    have hcross : ∀ x ∈ ({a p, b p} : Finset ℝ²), x ∉ ({d p, e p} : Finset ℝ²) := by
      intro x hx1 hx2
      have hxB : x ∈ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact ha p hp
        · exact hb p hp
      have hxp : x ≠ p := fun h => Finset.disjoint_left.mp hWB hp (h ▸ hxB)
      have hxM0 : x ∈ line[ℝ, a p, b p] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact left_mem_affineSpan_pair ℝ _ _
        · exact right_mem_affineSpan_pair ℝ _ _
      have hxM1 : x ∈ line[ℝ, d p, e p] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact left_mem_affineSpan_pair ℝ _ _
        · exact right_mem_affineSpan_pair ℝ _ _
      exact hneM p hp ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxM0 hM0_p hxp).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hxM1 hM1_p hxp))
    fin_cases j <;> fin_cases k
    · rfl
    · exact ((hab p hp) heq).elim
    · exact (hcross (a p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact (hcross (a p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact ((hab p hp).symm heq).elim
    · rfl
    · exact (hcross (b p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact (hcross (b p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact (hcross (a p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact (hcross (b p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · rfl
    · exact ((hde p hp) heq).elim
    · exact (hcross (a p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact (hcross (b p) (by simp) (by dsimp [anc] at heq; simp [heq])).elim
    · exact ((hde p hp).symm heq).elim
    · rfl
  have hpts_ex : ∀ L ∈ A, ∃ f : Fin 4 → ℝ², Function.Injective f ∧ ∀ i, f i ∈ W ∧ f i ∈ L := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL
    have hcard4 : (W.filter (fun p => p ∈ L)).card = 4 := four_points hL4
    let eqv := (W.filter (fun p => p ∈ L)).equivFinOfCardEq hcard4
    refine ⟨fun i => (eqv.symm i).1, fun i j h => eqv.symm.injective (Subtype.ext h), fun i => ?_⟩
    exact Finset.mem_filter.mp (eqv.symm i).2
  choose! pts hpts_inj hpts_mem using hpts_ex
  let fL : AffineSubspace ℝ ℝ² → Fin 4 × Fin 4 → ℝ² := fun L ij => anc (pts L ij.1) ij.2
  let Agood := A.filter (fun L => Function.Injective (fL L))
  let Abad := A.filter (fun L => ¬ Function.Injective (fL L))
  have hA_split : Agood.card + Abad.card = A.card := Finset.card_filter_add_card_filter_not _
  let uniqW : AffineSubspace ℝ ℝ² → ℝ² := fun M =>
    if h : ∃ p ∈ W, M ∈ w p then h.choose else 0
  have huniqW : ∀ {p : ℝ²} {M : AffineSubspace ℝ ℝ²}, p ∈ W → M ∈ w p → uniqW M = p := by
    intro p M hp hMp
    have hex : ∃ q ∈ W, M ∈ w q := ⟨p, hp, hMp⟩
    have hc := hex.choose_spec
    change (if h : ∃ q ∈ W, M ∈ w q then h.choose else 0) = p
    rw [dif_pos hex]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ hc.1 p hp hne) hc.2 hMp
  let mapBad : ℝ² × ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun xyz =>
    line[ℝ, uniqW line[ℝ, xyz.1, xyz.2.1], uniqW line[ℝ, xyz.1, xyz.2.2]]
  have hAbad_sub : Abad ⊆ (B ×ˢ (B ×ˢ B)).image mapBad := by
    intro L hL
    obtain ⟨hLA, hnotInj⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hLA
    unfold Function.Injective at hnotInj
    push Not at hnotInj
    obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, heq, hne_ij⟩ := hnotInj
    have hi_ne : i₁ ≠ i₂ := by
      intro hi
      subst hi
      apply hne_ij
      exact Prod.ext rfl (hanc_inj _ (hpts_mem L hLA i₁).1 heq)
    let p₁ := pts L i₁
    let p₂ := pts L i₂
    have hp₁W : p₁ ∈ W := (hpts_mem L hLA i₁).1
    have hp₂W : p₂ ∈ W := (hpts_mem L hLA i₂).1
    have hp₁₂ : p₁ ≠ p₂ := fun h => hi_ne (hpts_inj L hLA h)
    let x := anc p₁ j₁
    let y₁ := mate p₁ j₁
    let y₂ := mate p₂ j₂
    have hxB : x ∈ B := hanc_memB p₁ hp₁W j₁
    have hy₁B : y₁ ∈ B := by
      fin_cases j₁ <;> [exact hb p₁ hp₁W; exact ha p₁ hp₁W; exact he p₁ hp₁W; exact hd p₁ hp₁W]
    have hy₂B : y₂ ∈ B := by
      fin_cases j₂ <;> [exact hb p₂ hp₂W; exact ha p₂ hp₂W; exact he p₂ hp₂W; exact hd p₂ hp₂W]
    refine Finset.mem_image.mpr ⟨(x, y₁, y₂), Finset.mem_product.mpr ⟨hxB, Finset.mem_product.mpr ⟨hy₁B, hy₂B⟩⟩, ?_⟩
    have hM1 : line[ℝ, x, y₁] ∈ w p₁ := hanc_line p₁ hp₁W j₁
    have hM2 : line[ℝ, x, y₂] ∈ w p₂ := by
      change line[ℝ, fL L (i₁, j₁), mate p₂ j₂] ∈ w p₂
      rw [heq]
      exact hanc_line p₂ hp₂W j₂
    dsimp [mapBad]
    rw [huniqW hp₁W hM1, huniqW hp₂W hM2]
    exact line_through hL4 (hpts_mem L hLA i₁).2 (hpts_mem L hLA i₂).2 hp₁₂
  have hAbad_card : Abad.card ≤ B.card ^ 3 := by
    calc Abad.card ≤ ((B ×ˢ (B ×ˢ B)).image mapBad).card := Finset.card_le_card hAbad_sub
      _ ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_image_le
      _ = B.card ^ 3 := by simp [Finset.card_product]; ring
  have hAgood_spec : ∀ L ∈ Agood,
      L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      Function.Injective (pts L) ∧
      (∀ i : Fin 4, pts L i ∈ W ∧ pts L i ∈ L) ∧
      Function.Injective (fun ij : Fin 4 × Fin 4 =>
        match ij.2 with
        | 0 => a (pts L ij.1)
        | 1 => b (pts L ij.1)
        | 2 => d (pts L ij.1)
        | 3 => e (pts L ij.1)) := by
    intro L hL
    obtain ⟨hLA, hfinj⟩ := Finset.mem_filter.mp hL
    exact ⟨(Set.Finite.mem_toFinset _).mp hLA, hpts_inj L hLA, hpts_mem L hLA, hfinj⟩
  obtain ⟨χ, hχ_bound⟩ := avg_coloring_good a b d e ha hb hd he pts Agood hAgood_spec
  let colOf : ℝ² → Fin 4 := fun z => if hz : z ∈ B then χ ⟨z, hz⟩ else 0
  let V := W.filter (fun p =>
    colOf (a p) = 0 ∧ colOf (b p) = 1 ∧ colOf (d p) = 2 ∧ colOf (e p) = 3)
  refine ⟨colOf, V, Finset.filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpW, h0, h1, h2, h3⟩ := Finset.mem_filter.mp hp
    exact ⟨a p, ha p hpW, b p, hb p hpW, d p, hd p hpW, e p, he p hpW,
      h0, h1, h2, h3, hM₀ p hpW, hM₁ p hpW, hneM p hpW⟩
  · rw [hA_card, ← hA_split]
    have hgood : Agood.card ≤ 4 ^ 16 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard := hχ_bound
    have hbad' : Abad.card ≤ 4 ^ 16 * B.card ^ 3 :=
      hAbad_card.trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega

end Erdos101R3H2R7H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3_H2_R1.H1 :=
  Erdos101R3H2R7H1Proof.erdos_101_r3_h2_r7_h2_r3_h2_r1_h1
