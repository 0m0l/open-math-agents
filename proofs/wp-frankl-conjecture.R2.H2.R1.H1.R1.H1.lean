import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1_H1_R1
import Mathlib

/-!
Unconditional Proofs of Renaud's Bounded-Disjointness `3`-Set Theorem (1991) and Poonen's
Four-Element `3`-Set Cluster Theorem (1992) (`wp-frankl-conjecture.R2.H2.R1.H1.R1.H1`)

Proves `OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R1.H1` for arbitrary ground types `α` and arbitrary
finite singleton-free union-closed families `F : Finset (Set α)`:

1. Bounded-Disjointness `3`-Set Regime (Renaud 1991):
   If `{x, y, z} ∈ F` (`x ≠ y ∧ y ≠ z ∧ x ≠ z`) has at most one disjoint family member (`n₀ ≤ 1`),
   partition `F` into the `8` Venn slices on `{x, y, z}`. By singleton-freeness
   (`union_three_ne_self_of_no_singleton`) and fixed-core union injectivity
   (`injOn_union_of_inter_eq`), the union map `A ↦ A ∪ {x, y, z}` embeds each of the three
   `1`-intersection slices `F₁₀₀, F₀₁₀, F₀₀₁` injectively into `F₁₁₁.erase {x, y, z}`. Thus
   `n₁₀₀ + n₀₁₀ + n₀₀₁ ≤ 3 * (n₁₁₁ - 1)`, which with `n₀ ≤ 1` and `1 ≤ n₁₁₁` forces
   `3 * F.card ≤ 2 * (freq(x) + freq(y) + freq(z))`, so some `a ∈ {x, y, z}` satisfies
   `F.card ≤ 2 * freq(a)`.

2. Four-Element `3`-Set Cluster Theorem (Poonen 1992):
   If `{w, x, y}, {w, x, z}, {w, y, z} ∈ F` for pairwise distinct `w, x, y, z`, partition `F` into
   the `16` Venn slices `cell4 F w x y z bw bx by_ bz` on `{w, x, y, z}`. Using Poonen's integer
   weights `(3, 2, 2, 2)` on `(w, x, y, z)` (total weight `9`), the exact algebraic surplus
   `2 * (3 * freq(w) + 2 * freq(x) + 2 * freq(y) + 2 * freq(z)) - 9 * F.card` decomposes as a
   nonnegative integer linear combination of `12` fixed-union slice injections (`A ↦ A ∪ K` for
   `K ∈ {{w, x, y}, {w, x, z}, {w, y, z}}`) and `6` pairwise base-fiber inclusion-exclusion bounds
   (`c_a + c_b ≤ c₁₅ + c_{a ∨ b}` via `A ↦ A \ {w, x, y, z}` and `injOn_diff_of_inter_eq`). Hence
   `9 * F.card ≤ 2 * (3 * freq(w) + 2 * freq(x) + 2 * freq(y) + 2 * freq(z))`, forcing some
   `a ∈ {w, x, y, z}` to belong to at least half of the sets in `F`.
-/

section RenaudAndPoonenThreeSetRegimes

open OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R1

private def memiff {α : Type} (u : α) (b : Bool) (A : Set α) : Prop :=
  if b then u ∈ A else u ∉ A

private lemma memiff_union {α : Type} (u : α) (a b : Bool) {A B : Set α}
    (hA : memiff u a A) (hB : memiff u b B) :
    memiff u (a || b) (A ∪ B) := by
  cases a <;> cases b
  · simp only [memiff, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
    intro hu
    rcases hu with huA | huB
    · exact hA huA
    · exact hB huB
  · simp only [memiff, Bool.false_or, ↓reduceIte] at hB ⊢
    exact Set.mem_union_right A hB
  · simp only [memiff, Bool.true_or, ↓reduceIte] at hA ⊢
    exact Set.mem_union_left B hA
  · simp only [memiff, Bool.true_or, ↓reduceIte] at hA ⊢
    exact Set.mem_union_left B hA

/-- Splitting `G` by `memiff u true` and `memiff u false` preserves cardinality. -/
private lemma card_split_memiff {α : Type} (G : Finset (Set α)) (u : α) :
    (@Finset.filter _ (memiff u true) (fun _ => Classical.propDecidable _) G).card +
      (@Finset.filter _ (memiff u false) (fun _ => Classical.propDecidable _) G).card =
      G.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := G) (fun A : Set α => u ∈ A)
  have h1 : (@Finset.filter _ (memiff u true) (fun _ => Classical.propDecidable _) G) =
      G.filter (fun A : Set α => u ∈ A) := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) G A, Finset.mem_filter]
    rfl
  have h2 : (@Finset.filter _ (memiff u false) (fun _ => Classical.propDecidable _) G) =
      G.filter (fun A : Set α => u ∉ A) := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) G A, Finset.mem_filter]
    rfl
  rw [h1, h2]
  exact h

/-- Commuting a secondary filter `q` past a `memiff u` split of `G`. -/
private lemma card_filter_across_split {α : Type} (G : Finset (Set α)) (u : α)
    (q : Set α → Prop) :
    (@Finset.filter _ q (fun _ => Classical.propDecidable _) G).card =
      (@Finset.filter _ q (fun _ => Classical.propDecidable _)
        (@Finset.filter _ (memiff u true) (fun _ => Classical.propDecidable _) G)).card +
      (@Finset.filter _ q (fun _ => Classical.propDecidable _)
        (@Finset.filter _ (memiff u false) (fun _ => Classical.propDecidable _) G)).card := by
  let Gq := @Finset.filter _ q (fun _ => Classical.propDecidable _) G
  have h := (card_split_memiff Gq u).symm
  have hcomm : ∀ b : Bool,
      (@Finset.filter _ (memiff u b) (fun _ => Classical.propDecidable _) Gq) =
      (@Finset.filter _ q (fun _ => Classical.propDecidable _)
        (@Finset.filter _ (memiff u b) (fun _ => Classical.propDecidable _) G)) := by
    intro b
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Gq A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) G A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) G A]
    exact and_right_comm
  rw [hcomm true, hcomm false] at h
  exact h

/-! ### Part 1: Renaud's Bounded-Disjointness `3`-Set Regime -/

private noncomputable def cell3 {α : Type} (F : Finset (Set α)) (x y z : α)
    (bx by_ bz : Bool) : Finset (Set α) :=
  @Finset.filter _ (memiff z bz) (fun _ => Classical.propDecidable _)
    (@Finset.filter _ (memiff y by_) (fun _ => Classical.propDecidable _)
      (@Finset.filter _ (memiff x bx) (fun _ => Classical.propDecidable _) F))

private lemma mem_cell3_iff {α : Type} (F : Finset (Set α)) (x y z : α)
    (bx by_ bz : Bool) (A : Set α) :
    A ∈ cell3 F x y z bx by_ bz ↔
      A ∈ F ∧ memiff x bx A ∧ memiff y by_ A ∧ memiff z bz A := by
  dsimp [cell3]
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ A,
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ A,
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
  tauto

private lemma cell3_partition_cards {α : Type} (F : Finset (Set α)) (x y z : α) :
    F.card =
      (cell3 F x y z true true true).card + (cell3 F x y z true true false).card +
      (cell3 F x y z true false true).card + (cell3 F x y z true false false).card +
      (cell3 F x y z false true true).card + (cell3 F x y z false true false).card +
      (cell3 F x y z false false true).card + (cell3 F x y z false false false).card ∧
    (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell3 F x y z true true true).card + (cell3 F x y z true true false).card +
      (cell3 F x y z true false true).card + (cell3 F x y z true false false).card ∧
    (@Finset.filter _ (fun A => y ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell3 F x y z true true true).card + (cell3 F x y z true true false).card +
      (cell3 F x y z false true true).card + (cell3 F x y z false true false).card ∧
    (@Finset.filter _ (fun A => z ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell3 F x y z true true true).card + (cell3 F x y z true false true).card +
      (cell3 F x y z false true true).card + (cell3 F x y z false false true).card := by
  let S1 := @Finset.filter _ (memiff x true) (fun _ => Classical.propDecidable _) F
  let S0 := @Finset.filter _ (memiff x false) (fun _ => Classical.propDecidable _) F
  let S11 := @Finset.filter _ (memiff y true) (fun _ => Classical.propDecidable _) S1
  let S10 := @Finset.filter _ (memiff y false) (fun _ => Classical.propDecidable _) S1
  let S01 := @Finset.filter _ (memiff y true) (fun _ => Classical.propDecidable _) S0
  let S00 := @Finset.filter _ (memiff y false) (fun _ => Classical.propDecidable _) S0
  have hx : S1.card + S0.card = F.card := card_split_memiff F x
  have hy1 : S11.card + S10.card = S1.card := card_split_memiff S1 y
  have hy0 : S01.card + S00.card = S0.card := card_split_memiff S0 y
  have hz11 : (cell3 F x y z true true true).card + (cell3 F x y z true true false).card = S11.card :=
    card_split_memiff S11 z
  have hz10 : (cell3 F x y z true false true).card + (cell3 F x y z true false false).card = S10.card :=
    card_split_memiff S10 z
  have hz01 : (cell3 F x y z false true true).card + (cell3 F x y z false true false).card = S01.card :=
    card_split_memiff S01 z
  have hz00 : (cell3 F x y z false false true).card + (cell3 F x y z false false false).card = S00.card :=
    card_split_memiff S00 z
  have hfx_eq : (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F) = S1 := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
    rfl
  have hfy_eq : (@Finset.filter _ (fun A => y ∈ A) (fun _ => Classical.propDecidable _) F) =
      (@Finset.filter _ (memiff y true) (fun _ => Classical.propDecidable _) F) := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
    rfl
  have hfz_eq : (@Finset.filter _ (fun A => z ∈ A) (fun _ => Classical.propDecidable _) F) =
      (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) F) := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
    rfl
  have hfy_split : (@Finset.filter _ (memiff y true) (fun _ => Classical.propDecidable _) F).card =
      S11.card + S01.card := card_filter_across_split F x (memiff y true)
  have hfz_split0 : (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) F).card =
      (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) S1).card +
      (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) S0).card :=
    card_filter_across_split F x (memiff z true)
  have hfz_split11 : (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) S1).card =
      (cell3 F x y z true true true).card + (cell3 F x y z true false true).card :=
    card_filter_across_split S1 y (memiff z true)
  have hfz_split10 : (@Finset.filter _ (memiff z true) (fun _ => Classical.propDecidable _) S0).card =
      (cell3 F x y z false true true).card + (cell3 F x y z false false true).card :=
    card_filter_across_split S0 y (memiff z true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hx, ← hy1, ← hy0, ← hz11, ← hz10, ← hz01, ← hz00]
    ac_rfl
  · rw [hfx_eq, ← hy1, ← hz11, ← hz10]
    ac_rfl
  · rw [hfy_eq, hfy_split, ← hz11, ← hz01]
    ac_rfl
  · rw [hfz_eq, hfz_split0, hfz_split11, hfz_split10]
    ac_rfl

private lemma cell3_inter_eq {α : Type} (F : Finset (Set α)) (x y z : α) (bx by_ bz : Bool) :
    ∀ A ∈ cell3 F x y z bx by_ bz, ∀ B ∈ cell3 F x y z bx by_ bz,
      A ∩ ({x, y, z} : Set α) = B ∩ ({x, y, z} : Set α) := by
  intro A hA B hB
  rcases (mem_cell3_iff F x y z bx by_ bz A).mp hA with ⟨_, hAx, hAy, hAz⟩
  rcases (mem_cell3_iff F x y z bx by_ bz B).mp hB with ⟨_, hBx, hBy, hBz⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨huA, rfl | rfl | rfl⟩
    · refine ⟨?_, Or.inl rfl⟩
      cases bx <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAx hBx
      · exact False.elim (hAx huA)
      · exact hBx
    · refine ⟨?_, Or.inr (Or.inl rfl)⟩
      cases by_ <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAy hBy
      · exact False.elim (hAy huA)
      · exact hBy
    · refine ⟨?_, Or.inr (Or.inr rfl)⟩
      cases bz <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAz hBz
      · exact False.elim (hAz huA)
      · exact hBz
  · rintro ⟨huB, rfl | rfl | rfl⟩
    · refine ⟨?_, Or.inl rfl⟩
      cases bx <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAx hBx
      · exact False.elim (hBx huB)
      · exact hAx
    · refine ⟨?_, Or.inr (Or.inl rfl)⟩
      cases by_ <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAy hBy
      · exact False.elim (hBy huB)
      · exact hAy
    · refine ⟨?_, Or.inr (Or.inr rfl)⟩
      cases bz <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAz hBz
      · exact False.elim (hBz huB)
      · exact hAz

private lemma renaud_arith (cF cx cy cz c111 ce c110 c101 c100 c011 c010 c001 c000 : ℕ)
    (hF : cF = c111 + c110 + c101 + c100 + c011 + c010 + c001 + c000)
    (hx : cx = c111 + c110 + c101 + c100)
    (hy : cy = c111 + c110 + c011 + c010)
    (hz : cz = c111 + c101 + c011 + c001)
    (her : c111 - 1 = ce)
    (hpos : 1 ≤ c111)
    (h0 : c000 ≤ 1)
    (h100 : c100 ≤ ce)
    (h010 : c010 ≤ ce)
    (h001 : c001 ≤ ce) :
    cF ≤ 2 * cx ∨ cF ≤ 2 * cy ∨ cF ≤ 2 * cz := by
  have hsum : 3 * cF ≤ 2 * (cx + cy + cz) := by omega
  omega

private lemma renaud_bounded_disjoint_three_set {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hno1 : ¬ ∃ x : α, ({x} : Set α) ∈ F)
    (x y z : α) (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z)
    (hTF : ({x, y, z} : Set α) ∈ F)
    (hdisj1 : (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
        (fun _ => Classical.propDecidable _) F).card ≤ 1) :
    ∃ a : α,
      F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  classical
  let T : Set α := {x, y, z}
  have hxT : x ∈ T := Set.mem_insert x {y, z}
  have hyT : y ∈ T := Set.mem_insert_of_mem x (Set.mem_insert y {z})
  have hzT : z ∈ T := Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z))
  have hT_mem111 : T ∈ cell3 F x y z true true true :=
    (mem_cell3_iff F x y z true true true T).mpr ⟨hTF, hxT, hyT, hzT⟩
  have h111_erase : (cell3 F x y z true true true).card - 1 =
      ((cell3 F x y z true true true).erase T).card :=
    (Finset.card_erase_of_mem hT_mem111).symm
  have h111_pos : 1 ≤ (cell3 F x y z true true true).card :=
    Finset.card_pos.mpr ⟨T, hT_mem111⟩
  have h000_le1 : (cell3 F x y z false false false).card ≤ 1 := by
    have heq : cell3 F x y z false false false =
        (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
          (fun _ => Classical.propDecidable _) F) := by
      ext A
      rw [mem_cell3_iff, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
      rfl
    rwa [heq]
  have h100_le : (cell3 F x y z true false false).card ≤
      ((cell3 F x y z true true true).erase T).card := by
    refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ T) ?_ ?_
    · intro A hA
      rcases (mem_cell3_iff F x y z true false false A).mp (Finset.mem_coe.mp hA) with
        ⟨hAF, hxA, hyA, hzA⟩
      simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hxA hyA hzA
      rw [Finset.mem_coe, Finset.mem_erase, mem_cell3_iff]
      exact ⟨union_three_ne_self_of_no_singleton hno1 hAF hxA hyA hzA,
        hU A hAF T hTF, Set.mem_union_right A hxT,
        Set.mem_union_right A hyT, Set.mem_union_right A hzT⟩
    · exact injOn_union_of_inter_eq T (cell3 F x y z true false false)
        (cell3_inter_eq F x y z true false false)
  have h010_le : (cell3 F x y z false true false).card ≤
      ((cell3 F x y z true true true).erase T).card := by
    refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ T) ?_ ?_
    · intro A hA
      rcases (mem_cell3_iff F x y z false true false A).mp (Finset.mem_coe.mp hA) with
        ⟨hAF, hxA, hyA, hzA⟩
      simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hxA hyA hzA
      rw [Finset.mem_coe, Finset.mem_erase, mem_cell3_iff]
      have hT_perm : ({y, x, z} : Set α) = T := by
        ext u; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hne : A ∪ T ≠ T := by
        rw [← hT_perm]
        exact union_three_ne_self_of_no_singleton hno1 hAF hyA hxA hzA
      exact ⟨hne, hU A hAF T hTF, Set.mem_union_right A hxT,
        Set.mem_union_right A hyT, Set.mem_union_right A hzT⟩
    · exact injOn_union_of_inter_eq T (cell3 F x y z false true false)
        (cell3_inter_eq F x y z false true false)
  have h001_le : (cell3 F x y z false false true).card ≤
      ((cell3 F x y z true true true).erase T).card := by
    refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ T) ?_ ?_
    · intro A hA
      rcases (mem_cell3_iff F x y z false false true A).mp (Finset.mem_coe.mp hA) with
        ⟨hAF, hxA, hyA, hzA⟩
      simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hxA hyA hzA
      rw [Finset.mem_coe, Finset.mem_erase, mem_cell3_iff]
      have hT_perm : ({z, x, y} : Set α) = T := by
        ext u; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hne : A ∪ T ≠ T := by
        rw [← hT_perm]
        exact union_three_ne_self_of_no_singleton hno1 hAF hzA hxA hyA
      exact ⟨hne, hU A hAF T hTF, Set.mem_union_right A hxT,
        Set.mem_union_right A hyT, Set.mem_union_right A hzT⟩
    · exact injOn_union_of_inter_eq T (cell3 F x y z false false true)
        (cell3_inter_eq F x y z false false true)
  obtain ⟨hF_tot, hFx_tot, hFy_tot, hFz_tot⟩ := cell3_partition_cards F x y z
  rcases renaud_arith F.card
      (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F).card
      (@Finset.filter _ (fun A => y ∈ A) (fun _ => Classical.propDecidable _) F).card
      (@Finset.filter _ (fun A => z ∈ A) (fun _ => Classical.propDecidable _) F).card
      (cell3 F x y z true true true).card
      ((cell3 F x y z true true true).erase T).card
      (cell3 F x y z true true false).card
      (cell3 F x y z true false true).card
      (cell3 F x y z true false false).card
      (cell3 F x y z false true true).card
      (cell3 F x y z false true false).card
      (cell3 F x y z false false true).card
      (cell3 F x y z false false false).card
      hF_tot hFx_tot hFy_tot hFz_tot h111_erase h111_pos h000_le1 h100_le h010_le h001_le
    with h2x | h2y | h2z
  · exact ⟨x, h2x⟩
  · exact ⟨y, h2y⟩
  · exact ⟨z, h2z⟩

/-! ### Part 2: Poonen's Four-Element `3`-Set Cluster Theorem -/

private noncomputable def cell4 {α : Type} (F : Finset (Set α)) (w x y z : α)
    (bw bx by_ bz : Bool) : Finset (Set α) :=
  cell3 (@Finset.filter _ (memiff w bw) (fun _ => Classical.propDecidable _) F) x y z bx by_ bz

private lemma mem_cell4_iff {α : Type} (F : Finset (Set α)) (w x y z : α)
    (bw bx by_ bz : Bool) (A : Set α) :
    A ∈ cell4 F w x y z bw bx by_ bz ↔
      A ∈ F ∧ memiff w bw A ∧ memiff x bx A ∧ memiff y by_ A ∧ memiff z bz A := by
  dsimp [cell4]
  rw [mem_cell3_iff, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
  tauto

private lemma cell4_partition_cards {α : Type} (F : Finset (Set α)) (w x y z : α) :
    F.card =
      (cell4 F w x y z true true true true).card + (cell4 F w x y z true true true false).card +
      (cell4 F w x y z true true false true).card + (cell4 F w x y z true true false false).card +
      (cell4 F w x y z true false true true).card + (cell4 F w x y z true false true false).card +
      (cell4 F w x y z true false false true).card + (cell4 F w x y z true false false false).card +
      (cell4 F w x y z false true true true).card + (cell4 F w x y z false true true false).card +
      (cell4 F w x y z false true false true).card + (cell4 F w x y z false true false false).card +
      (cell4 F w x y z false false true true).card + (cell4 F w x y z false false true false).card +
      (cell4 F w x y z false false false true).card + (cell4 F w x y z false false false false).card ∧
    (@Finset.filter _ (fun A => w ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell4 F w x y z true true true true).card + (cell4 F w x y z true true true false).card +
      (cell4 F w x y z true true false true).card + (cell4 F w x y z true true false false).card +
      (cell4 F w x y z true false true true).card + (cell4 F w x y z true false true false).card +
      (cell4 F w x y z true false false true).card + (cell4 F w x y z true false false false).card ∧
    (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell4 F w x y z true true true true).card + (cell4 F w x y z true true true false).card +
      (cell4 F w x y z true true false true).card + (cell4 F w x y z true true false false).card +
      (cell4 F w x y z false true true true).card + (cell4 F w x y z false true true false).card +
      (cell4 F w x y z false true false true).card + (cell4 F w x y z false true false false).card ∧
    (@Finset.filter _ (fun A => y ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell4 F w x y z true true true true).card + (cell4 F w x y z true true true false).card +
      (cell4 F w x y z true false true true).card + (cell4 F w x y z true false true false).card +
      (cell4 F w x y z false true true true).card + (cell4 F w x y z false true true false).card +
      (cell4 F w x y z false false true true).card + (cell4 F w x y z false false true false).card ∧
    (@Finset.filter _ (fun A => z ∈ A) (fun _ => Classical.propDecidable _) F).card =
      (cell4 F w x y z true true true true).card + (cell4 F w x y z true true false true).card +
      (cell4 F w x y z true false true true).card + (cell4 F w x y z true false false true).card +
      (cell4 F w x y z false true true true).card + (cell4 F w x y z false true false true).card +
      (cell4 F w x y z false false true true).card + (cell4 F w x y z false false false true).card := by
  let Fw1 := @Finset.filter _ (memiff w true) (fun _ => Classical.propDecidable _) F
  let Fw0 := @Finset.filter _ (memiff w false) (fun _ => Classical.propDecidable _) F
  have hw : Fw1.card + Fw0.card = F.card := card_split_memiff F w
  obtain ⟨h1_tot, h1_x, h1_y, h1_z⟩ := cell3_partition_cards Fw1 x y z
  obtain ⟨h0_tot, h0_x, h0_y, h0_z⟩ := cell3_partition_cards Fw0 x y z
  have hfw_eq : (@Finset.filter _ (fun A => w ∈ A) (fun _ => Classical.propDecidable _) F) = Fw1 := by
    ext A
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A,
      @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) F A]
    rfl
  have hfx_split := card_filter_across_split F w (fun A => x ∈ A)
  have hfy_split := card_filter_across_split F w (fun A => y ∈ A)
  have hfz_split := card_filter_across_split F w (fun A => z ∈ A)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, h1_tot, h0_tot]
    dsimp only [cell4, Fw1, Fw0]
    ac_rfl
  · rw [hfw_eq, h1_tot]
    rfl
  · rw [hfx_split, h1_x, h0_x]
    dsimp only [cell4, Fw1, Fw0]
    ac_rfl
  · rw [hfy_split, h1_y, h0_y]
    dsimp only [cell4, Fw1, Fw0]
    ac_rfl
  · rw [hfz_split, h1_z, h0_z]
    dsimp only [cell4, Fw1, Fw0]
    ac_rfl

private lemma cell4_inter_eq_sub {α : Type} (F : Finset (Set α)) (w x y z : α)
    (bw bx by_ bz : Bool) {S : Set α} (hS : S ⊆ ({w, x, y, z} : Set α)) :
    ∀ A ∈ cell4 F w x y z bw bx by_ bz, ∀ B ∈ cell4 F w x y z bw bx by_ bz,
      A ∩ S = B ∩ S := by
  intro A hA B hB
  rcases (mem_cell4_iff F w x y z bw bx by_ bz A).mp hA with ⟨_, hAw, hAx, hAy, hAz⟩
  rcases (mem_cell4_iff F w x y z bw bx by_ bz B).mp hB with ⟨_, hBw, hBx, hBy, hBz⟩
  ext u
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨huA, huS⟩
    have hu4 : u ∈ ({w, x, y, z} : Set α) := hS huS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu4
    refine ⟨?_, huS⟩
    rcases hu4 with rfl | rfl | rfl | rfl
    · cases bw <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAw hBw
      · exact False.elim (hAw huA)
      · exact hBw
    · cases bx <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAx hBx
      · exact False.elim (hAx huA)
      · exact hBx
    · cases by_ <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAy hBy
      · exact False.elim (hAy huA)
      · exact hBy
    · cases bz <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAz hBz
      · exact False.elim (hAz huA)
      · exact hBz
  · rintro ⟨huB, huS⟩
    have hu4 : u ∈ ({w, x, y, z} : Set α) := hS huS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu4
    refine ⟨?_, huS⟩
    rcases hu4 with rfl | rfl | rfl | rfl
    · cases bw <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAw hBw
      · exact False.elim (hBw huB)
      · exact hAw
    · cases bx <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAx hBx
      · exact False.elim (hBx huB)
      · exact hAx
    · cases by_ <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAy hBy
      · exact False.elim (hBy huB)
      · exact hAy
    · cases bz <;> simp only [memiff, ↓reduceIte, Bool.false_eq_true] at hAz hBz
      · exact False.elim (hBz huB)
      · exact hAz

private lemma cell4_le_wxy {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (w x y z : α) (hwz : w ≠ z) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwxy : ({w, x, y} : Set α) ∈ F) (bw bx by_ bz : Bool) :
    (cell4 F w x y z bw bx by_ bz).card ≤ (cell4 F w x y z true true true bz).card := by
  refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ ({w, x, y} : Set α)) ?_ ?_
  · intro A hA
    rcases (mem_cell4_iff F w x y z bw bx by_ bz A).mp (Finset.mem_coe.mp hA) with
      ⟨hAF, _, _, _, hAz⟩
    rw [Finset.mem_coe, mem_cell4_iff]
    refine ⟨hU A hAF ({w, x, y} : Set α) hwxy,
      Set.mem_union_right A (Set.mem_insert w {x, y}),
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert x {y})),
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert_of_mem x (Set.mem_singleton y))),
      ?_⟩
    cases bz
    · simp only [memiff, Bool.false_eq_true, ↓reduceIte] at hAz ⊢
      intro hzU
      rcases hzU with hzA | hzK
      · exact hAz hzA
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzK
        rcases hzK with rfl | rfl | rfl
        · exact hwz rfl
        · exact hxz rfl
        · exact hyz rfl
    · simp only [memiff, ↓reduceIte] at hAz ⊢
      exact Set.mem_union_left ({w, x, y} : Set α) hAz
  · refine injOn_union_of_inter_eq ({w, x, y} : Set α) (cell4 F w x y z bw bx by_ bz)
      (cell4_inter_eq_sub F w x y z bw bx by_ bz ?_)
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    tauto

private lemma cell4_le_wxz {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (w x y z : α) (hwy : w ≠ y) (hxy : x ≠ y) (hyz : y ≠ z)
    (hwxz : ({w, x, z} : Set α) ∈ F) (bw bx by_ bz : Bool) :
    (cell4 F w x y z bw bx by_ bz).card ≤ (cell4 F w x y z true true by_ true).card := by
  refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ ({w, x, z} : Set α)) ?_ ?_
  · intro A hA
    rcases (mem_cell4_iff F w x y z bw bx by_ bz A).mp (Finset.mem_coe.mp hA) with
      ⟨hAF, _, _, hAy, _⟩
    rw [Finset.mem_coe, mem_cell4_iff]
    refine ⟨hU A hAF ({w, x, z} : Set α) hwxz,
      Set.mem_union_right A (Set.mem_insert w {x, z}),
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert x {z})),
      ?_,
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert_of_mem x (Set.mem_singleton z)))⟩
    cases by_
    · simp only [memiff, Bool.false_eq_true, ↓reduceIte] at hAy ⊢
      intro hyU
      rcases hyU with hyA | hyK
      · exact hAy hyA
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyK
        rcases hyK with rfl | rfl | rfl
        · exact hwy rfl
        · exact hxy rfl
        · exact hyz.symm rfl
    · simp only [memiff, ↓reduceIte] at hAy ⊢
      exact Set.mem_union_left ({w, x, z} : Set α) hAy
  · refine injOn_union_of_inter_eq ({w, x, z} : Set α) (cell4 F w x y z bw bx by_ bz)
      (cell4_inter_eq_sub F w x y z bw bx by_ bz ?_)
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    tauto

private lemma cell4_le_wyz {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (w x y z : α) (hwx : w ≠ x) (hxy : x ≠ y) (hxz : x ≠ z)
    (hwyz : ({w, y, z} : Set α) ∈ F) (bw bx by_ bz : Bool) :
    (cell4 F w x y z bw bx by_ bz).card ≤ (cell4 F w x y z true bx true true).card := by
  refine Finset.card_le_card_of_injOn (fun A : Set α => A ∪ ({w, y, z} : Set α)) ?_ ?_
  · intro A hA
    rcases (mem_cell4_iff F w x y z bw bx by_ bz A).mp (Finset.mem_coe.mp hA) with
      ⟨hAF, _, hAx, _, _⟩
    rw [Finset.mem_coe, mem_cell4_iff]
    refine ⟨hU A hAF ({w, y, z} : Set α) hwyz,
      Set.mem_union_right A (Set.mem_insert w {y, z}),
      ?_,
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert y {z})),
      Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert_of_mem y (Set.mem_singleton z)))⟩
    cases bx
    · simp only [memiff, Bool.false_eq_true, ↓reduceIte] at hAx ⊢
      intro hxU
      rcases hxU with hxA | hxK
      · exact hAx hxA
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxK
        rcases hxK with rfl | rfl | rfl
        · exact hwx rfl
        · exact hxy.symm rfl
        · exact hxz.symm rfl
    · simp only [memiff, ↓reduceIte] at hAx ⊢
      exact Set.mem_union_left ({w, y, z} : Set α) hAx
  · refine injOn_union_of_inter_eq ({w, y, z} : Set α) (cell4 F w x y z bw bx by_ bz)
      (cell4_inter_eq_sub F w x y z bw bx by_ bz ?_)
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    tauto

private lemma cell4_pair_card_bound {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (w x y z : α)
    (hwxy : ({w, x, y} : Set α) ∈ F) (hwxz : ({w, x, z} : Set α) ∈ F)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Bool) :
    (cell4 F w x y z a₁ a₂ a₃ a₄).card + (cell4 F w x y z b₁ b₂ b₃ b₄).card ≤
      (cell4 F w x y z true true true true).card +
        (cell4 F w x y z (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) (a₄ || b₄)).card := by
  classical
  let S₄ : Set α := {w, x, y, z}
  let base : Set α → Set α := fun A => A \ S₄
  let Ga := cell4 F w x y z a₁ a₂ a₃ a₄
  let Gb := cell4 F w x y z b₁ b₂ b₃ b₄
  let Gtop := cell4 F w x y z true true true true
  let Gor := cell4 F w x y z (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) (a₄ || b₄)
  have hinj : ∀ (c₁ c₂ c₃ c₄ : Bool),
      Set.InjOn base (cell4 F w x y z c₁ c₂ c₃ c₄ : Set (Set α)) :=
    fun c₁ c₂ c₃ c₄ =>
      injOn_diff_of_inter_eq S₄ (cell4 F w x y z c₁ c₂ c₃ c₄)
        (cell4_inter_eq_sub F w x y z c₁ c₂ c₃ c₄ Set.Subset.rfl)
  let Ia := Ga.image base
  let Ib := Gb.image base
  let Itop := Gtop.image base
  let Ior := Gor.image base
  have hca : Ia.card = Ga.card := Finset.card_image_of_injOn (hinj a₁ a₂ a₃ a₄)
  have hcb : Ib.card = Gb.card := Finset.card_image_of_injOn (hinj b₁ b₂ b₃ b₄)
  have hctop : Itop.card = Gtop.card := Finset.card_image_of_injOn (hinj true true true true)
  have hcor : Ior.card = Gor.card :=
    Finset.card_image_of_injOn (hinj (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) (a₄ || b₄))
  have hie : (Ia ∪ Ib).card + (Ia ∩ Ib).card = Ia.card + Ib.card :=
    Finset.card_union_add_card_inter Ia Ib
  have hsub_top : Ia ∪ Ib ⊆ Itop := by
    intro B hB
    have hexF : ∃ A ∈ F, base A = B := by
      rcases Finset.mem_union.mp hB with hBa | hBb
      · rcases Finset.mem_image.mp hBa with ⟨A, hAGa, rfl⟩
        exact ⟨A, ((mem_cell4_iff F w x y z a₁ a₂ a₃ a₄ A).mp hAGa).1, rfl⟩
      · rcases Finset.mem_image.mp hBb with ⟨A, hAGb, rfl⟩
        exact ⟨A, ((mem_cell4_iff F w x y z b₁ b₂ b₃ b₄ A).mp hAGb).1, rfl⟩
    obtain ⟨A, hAF, rfl⟩ := hexF
    let C : Set α := (A ∪ ({w, x, y} : Set α)) ∪ ({w, x, z} : Set α)
    have hCF : C ∈ F := hU (A ∪ ({w, x, y} : Set α)) (hU A hAF ({w, x, y} : Set α) hwxy)
      ({w, x, z} : Set α) hwxz
    have hCGtop : C ∈ Gtop := by
      rw [mem_cell4_iff]
      refine ⟨hCF, ?_, ?_, ?_, ?_⟩
      · exact Set.mem_union_left _ (Set.mem_union_right A (Set.mem_insert w {x, y}))
      · exact Set.mem_union_left _ (Set.mem_union_right A (Set.mem_insert_of_mem w (Set.mem_insert x {y})))
      · exact Set.mem_union_left _ (Set.mem_union_right A
          (Set.mem_insert_of_mem w (Set.mem_insert_of_mem x (Set.mem_singleton y))))
      · exact Set.mem_union_right _
          (Set.mem_insert_of_mem w (Set.mem_insert_of_mem x (Set.mem_singleton z)))
    have hbaseC : base C = base A := by
      ext u
      simp only [base, C, S₄, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hbaseC]
    exact Finset.mem_image_of_mem base hCGtop
  have hsub_or : Ia ∩ Ib ⊆ Ior := by
    intro B hB
    rcases Finset.mem_inter.mp hB with ⟨hBa, hBb⟩
    rcases Finset.mem_image.mp hBa with ⟨A, hAGa, hbaseA⟩
    rcases Finset.mem_image.mp hBb with ⟨A', hAGb, hbaseA'⟩
    rcases (mem_cell4_iff F w x y z a₁ a₂ a₃ a₄ A).mp hAGa with ⟨hAF, hAw, hAx, hAy, hAz⟩
    rcases (mem_cell4_iff F w x y z b₁ b₂ b₃ b₄ A').mp hAGb with ⟨hA'F, hA'w, hA'x, hA'y, hA'z⟩
    have hUU_or : A ∪ A' ∈ Gor :=
      (mem_cell4_iff F w x y z (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) (a₄ || b₄) (A ∪ A')).mpr
        ⟨hU A hAF A' hA'F,
          memiff_union w a₁ b₁ hAw hA'w,
          memiff_union x a₂ b₂ hAx hA'x,
          memiff_union y a₃ b₃ hAy hA'y,
          memiff_union z a₄ b₄ hAz hA'z⟩
    have hbaseUU : base (A ∪ A') = B := by
      ext u
      have huA := Set.ext_iff.mp hbaseA u
      have huA' := Set.ext_iff.mp hbaseA' u
      simp only [base, Set.mem_sdiff, Set.mem_union] at huA huA' ⊢
      tauto
    rw [← hbaseUU]
    exact Finset.mem_image_of_mem base hUU_or
  have hle_top : (Ia ∪ Ib).card ≤ Itop.card := Finset.card_le_card hsub_top
  have hle_or : (Ia ∩ Ib).card ≤ Ior.card := Finset.card_le_card hsub_or
  calc
    (cell4 F w x y z a₁ a₂ a₃ a₄).card + (cell4 F w x y z b₁ b₂ b₃ b₄).card
      = Ia.card + Ib.card := by rw [hca, hcb]
    _ = (Ia ∪ Ib).card + (Ia ∩ Ib).card := hie.symm
    _ ≤ Itop.card + Ior.card := Nat.add_le_add hle_top hle_or
    _ = (cell4 F w x y z true true true true).card +
          (cell4 F w x y z (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) (a₄ || b₄)).card := by
        rw [hctop, hcor]

private lemma poonen_pigeonhole (cF cw cx cy cz : ℕ)
    (h9 : 9 * cF ≤ 2 * (3 * cw + 2 * cx + 2 * cy + 2 * cz)) :
    cF ≤ 2 * cw ∨ cF ≤ 2 * cx ∨ cF ≤ 2 * cy ∨ cF ≤ 2 * cz := by
  omega

private lemma cancel_add_le (A B L R : ℕ) (hid : A + R = B + L) (hle : L ≤ R) :
    A ≤ B := by
  omega

private lemma poonen_arith
    (cF cw cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℕ)
    (hF : cF = c15 + c7 + c11 + c3 + c13 + c5 + c9 + c1 + c14 + c6 + c10 + c2 + c12 + c4 + c8 + c0)
    (hw : cw = c15 + c7 + c11 + c3 + c13 + c5 + c9 + c1)
    (hx : cx = c15 + c7 + c11 + c3 + c14 + c6 + c10 + c2)
    (hy : cy = c15 + c7 + c13 + c5 + c14 + c6 + c12 + c4)
    (hz : cz = c15 + c11 + c13 + c9 + c14 + c10 + c12 + c8)
    (hu_0_7 : c0 ≤ c7) (hu_0_11 : c0 ≤ c11) (hu_0_13 : c0 ≤ c13)
    (hu_2_7 : c2 ≤ c7) (hu_2_11 : c2 ≤ c11) (hu_2_15 : c2 ≤ c15)
    (hu_4_7 : c4 ≤ c7) (hu_4_13 : c4 ≤ c13) (hu_4_15 : c4 ≤ c15)
    (hu_8_11 : c8 ≤ c11) (hu_8_13 : c8 ≤ c13) (hu_8_15 : c8 ≤ c15)
    (hp_1_2 : c1 + c2 ≤ c15 + c3)
    (hp_1_4 : c1 + c4 ≤ c15 + c5)
    (hp_1_8 : c1 + c8 ≤ c15 + c9)
    (hp_6_8 : c6 + c8 ≤ c15 + c14)
    (hp_10_4 : c10 + c4 ≤ c15 + c14)
    (hp_12_2 : c12 + c2 ≤ c15 + c14) :
    cF ≤ 2 * cw ∨ cF ≤ 2 * cx ∨ cF ≤ 2 * cy ∨ cF ≤ 2 * cz := by
  have hb0 : (3 * c0 + 3 * c0) + 3 * c0 ≤ (3 * c7 + 3 * c11) + 3 * c13 :=
    Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left 3 hu_0_7) (Nat.mul_le_mul_left 3 hu_0_11))
      (Nat.mul_le_mul_left 3 hu_0_13)
  have hb2 : (c2 + c2) + c2 ≤ (c7 + c11) + c15 :=
    Nat.add_le_add (Nat.add_le_add hu_2_7 hu_2_11) hu_2_15
  have hb4 : (c4 + c4) + c4 ≤ (c7 + c13) + c15 :=
    Nat.add_le_add (Nat.add_le_add hu_4_7 hu_4_13) hu_4_15
  have hb8 : (c8 + c8) + c8 ≤ (c11 + c13) + c15 :=
    Nat.add_le_add (Nat.add_le_add hu_8_11 hu_8_13) hu_8_15
  have hbp1 : ((c1 + c2) + (c1 + c4)) + (c1 + c8) ≤ ((c15 + c3) + (c15 + c5)) + (c15 + c9) :=
    Nat.add_le_add (Nat.add_le_add hp_1_2 hp_1_4) hp_1_8
  have hbp2 : ((c6 + c8) + (c10 + c4)) + (c12 + c2) ≤ ((c15 + c14) + (c15 + c14)) + (c15 + c14) :=
    Nat.add_le_add (Nat.add_le_add hp_6_8 hp_10_4) hp_12_2
  have hLR := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hb0 hb2) (Nat.add_le_add hb4 hb8))
    (Nat.add_le_add hbp1 hbp2)
  have hid :
      9 * cF +
        ((((3 * c7 + 3 * c11) + 3 * c13 + ((c7 + c11) + c15)) +
          (((c7 + c13) + c15) + ((c11 + c13) + c15))) +
         ((((c15 + c3) + (c15 + c5)) + (c15 + c9)) +
          (((c15 + c14) + (c15 + c14)) + (c15 + c14)))) =
      2 * (3 * cw + 2 * cx + 2 * cy + 2 * cz) +
        ((((3 * c0 + 3 * c0) + 3 * c0 + ((c2 + c2) + c2)) +
          (((c4 + c4) + c4) + ((c8 + c8) + c8))) +
         ((((c1 + c2) + (c1 + c4)) + (c1 + c8)) +
          (((c6 + c8) + (c10 + c4)) + (c12 + c2)))) := by
    rw [hF, hw, hx, hy, hz]
    ring
  exact poonen_pigeonhole cF cw cx cy cz (cancel_add_le _ _ _ _ hid hLR)

private lemma poonen_four_element_cluster {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (w x y z : α)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwxy : ({w, x, y} : Set α) ∈ F)
    (hwxz : ({w, x, z} : Set α) ∈ F)
    (hwyz : ({w, y, z} : Set α) ∈ F) :
    ∃ a : α,
      F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  obtain ⟨hF_tot, hFw_tot, hFx_tot, hFy_tot, hFz_tot⟩ := cell4_partition_cards F w x y z
  have hu_0_7 := cell4_le_wxy F hU w x y z hwz hxz hyz hwxy false false false false
  have hu_0_11 := cell4_le_wxz F hU w x y z hwy hxy hyz hwxz false false false false
  have hu_0_13 := cell4_le_wyz F hU w x y z hwx hxy hxz hwyz false false false false
  have hu_2_7 := cell4_le_wxy F hU w x y z hwz hxz hyz hwxy false true false false
  have hu_2_11 := cell4_le_wxz F hU w x y z hwy hxy hyz hwxz false true false false
  have hu_2_15 := cell4_le_wyz F hU w x y z hwx hxy hxz hwyz false true false false
  have hu_4_7 := cell4_le_wxy F hU w x y z hwz hxz hyz hwxy false false true false
  have hu_4_13 := cell4_le_wyz F hU w x y z hwx hxy hxz hwyz false false true false
  have hu_4_15 := cell4_le_wxz F hU w x y z hwy hxy hyz hwxz false false true false
  have hu_8_11 := cell4_le_wxz F hU w x y z hwy hxy hyz hwxz false false false true
  have hu_8_13 := cell4_le_wyz F hU w x y z hwx hxy hxz hwyz false false false true
  have hu_8_15 := cell4_le_wxy F hU w x y z hwz hxz hyz hwxy false false false true
  have hp_1_2 : (cell4 F w x y z true false false false).card +
      (cell4 F w x y z false true false false).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z true true false false).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz true false false false false true false false
  have hp_1_4 : (cell4 F w x y z true false false false).card +
      (cell4 F w x y z false false true false).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z true false true false).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz true false false false false false true false
  have hp_1_8 : (cell4 F w x y z true false false false).card +
      (cell4 F w x y z false false false true).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z true false false true).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz true false false false false false false true
  have hp_6_8 : (cell4 F w x y z false true true false).card +
      (cell4 F w x y z false false false true).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z false true true true).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz false true true false false false false true
  have hp_10_4 : (cell4 F w x y z false true false true).card +
      (cell4 F w x y z false false true false).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z false true true true).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz false true false true false false true false
  have hp_12_2 : (cell4 F w x y z false false true true).card +
      (cell4 F w x y z false true false false).card ≤
      (cell4 F w x y z true true true true).card +
      (cell4 F w x y z false true true true).card :=
    cell4_pair_card_bound F hU w x y z hwxy hwxz false false true true false true false false
  rcases poonen_arith F.card
      (@Finset.filter _ (fun A => w ∈ A) (fun _ => Classical.propDecidable _) F).card
      (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F).card
      (@Finset.filter _ (fun A => y ∈ A) (fun _ => Classical.propDecidable _) F).card
      (@Finset.filter _ (fun A => z ∈ A) (fun _ => Classical.propDecidable _) F).card
      (cell4 F w x y z false false false false).card
      (cell4 F w x y z true false false false).card
      (cell4 F w x y z false true false false).card
      (cell4 F w x y z true true false false).card
      (cell4 F w x y z false false true false).card
      (cell4 F w x y z true false true false).card
      (cell4 F w x y z false true true false).card
      (cell4 F w x y z true true true false).card
      (cell4 F w x y z false false false true).card
      (cell4 F w x y z true false false true).card
      (cell4 F w x y z false true false true).card
      (cell4 F w x y z true true false true).card
      (cell4 F w x y z false false true true).card
      (cell4 F w x y z true false true true).card
      (cell4 F w x y z false true true true).card
      (cell4 F w x y z true true true true).card
      hF_tot hFw_tot hFx_tot hFy_tot hFz_tot
      hu_0_7 hu_0_11 hu_0_13
      hu_2_7 hu_2_11 hu_2_15
      hu_4_7 hu_4_13 hu_4_15
      hu_8_11 hu_8_13 hu_8_15
      hp_1_2 hp_1_4 hp_1_8 hp_6_8 hp_10_4 hp_12_2
    with h2w | h2x | h2y | h2z
  · exact ⟨w, h2w⟩
  · exact ⟨x, h2x⟩
  · exact ⟨y, h2y⟩
  · exact ⟨z, h2z⟩

end RenaudAndPoonenThreeSetRegimes

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro α F hU hno1 hreg
  rcases hreg with
    ⟨x, y, z, hxy, hyz, hxz, hTF, hdisj1⟩ |
    ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, hwxy, hwxz, hwyz⟩
  · exact renaud_bounded_disjoint_three_set F hU hno1 x y z hxy hyz hxz hTF hdisj1
  · exact poonen_four_element_cluster F hU w x y z hwx hwy hwz hxy hxz hyz hwxy hwxz hwyz
