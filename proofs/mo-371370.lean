import OMAStatements.S_mo_371370
import Mathlib

open Filter

namespace OMA.S_mo_371370_proof

open OMA.S_mo_371370

private lemma isolated_star_sharp {C n d : ℕ} (hd : 0 < d) (edge : Edges C n)
    (hbir : Biregular d edge) (S : Finset (Fin (C * n)))
    (hstar : ∃ r ∈ S, ∀ l, edge l r = true → ∀ r' ∈ S, edge l r' = true → r' = r) :
    SharpExpansion d edge S := by
  classical
  rcases hstar with ⟨r, hrS, huniq⟩
  intro k hk
  refine ⟨?_, ?_⟩
  · intro X hXcov hXne hXk
    rcases le_or_gt k d with hkd | hdk
    · rw [min_eq_left hkd]
      rcases hXne with ⟨l, hlX⟩
      have hlcov := hXcov hlX
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hlcov
      rcases hlcov with ⟨r', hr'S, hlr'⟩
      have hr'N : r' ∈ neighbors edge S X :=
        Finset.mem_filter.mpr ⟨hr'S, l, hlX, hlr'⟩
      have hpos : 1 ≤ (neighbors edge S X).card := Finset.card_pos.mpr ⟨r', hr'N⟩
      calc X.card ≤ k := hXk
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * (neighbors edge S X).card := Nat.mul_le_mul_left k hpos
    · rw [min_eq_right hdk.le]
      have h1 : X.card ≤ ∑ l ∈ X, ∑ r' ∈ neighbors edge S X, if edge l r' = true then 1 else 0 := by
        calc X.card = ∑ _l ∈ X, 1 := by simp
          _ ≤ ∑ l ∈ X, ∑ r' ∈ neighbors edge S X, if edge l r' = true then 1 else 0 := by
              refine Finset.sum_le_sum fun l hlX => ?_
              have hlcov := hXcov hlX
              simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hlcov
              rcases hlcov with ⟨r', hr'S, hlr'⟩
              have hr'N : r' ∈ neighbors edge S X :=
                Finset.mem_filter.mpr ⟨hr'S, l, hlX, hlr'⟩
              have hle := Finset.single_le_sum
                (f := fun r' => if edge l r' = true then 1 else 0)
                (fun _ _ => Nat.zero_le _) hr'N
              simpa [hlr'] using hle
      rw [Finset.sum_comm] at h1
      refine h1.trans ?_
      calc ∑ r' ∈ neighbors edge S X, ∑ l ∈ X, (if edge l r' = true then 1 else 0)
          ≤ ∑ _r' ∈ neighbors edge S X, d := by
            refine Finset.sum_le_sum fun r' _ => ?_
            have hle1 : (∑ l ∈ X, if edge l r' = true then 1 else 0) =
                (X.filter fun l => edge l r' = true).card := by
              rw [Finset.card_filter]
            rw [hle1]
            have hsub : X.filter (fun l => edge l r' = true) ⊆
                Finset.univ.filter (fun l => edge l r' = true) := by
              intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              exact hl.2
            exact (Finset.card_le_card hsub).trans (hbir.2 r').le
        _ = d * (neighbors edge S X).card := by simp [Nat.mul_comm]
  · let Nr := Finset.univ.filter fun l : Fin n => edge l r = true
    have hNr : Nr.card = d := hbir.2 r
    have hmin_le : min k d ≤ Nr.card := by rw [hNr]; exact min_le_right k d
    rcases Finset.exists_subset_card_eq hmin_le with ⟨X, hXsub, hXcard⟩
    have hXne : X.Nonempty := by
      rw [← Finset.card_pos, hXcard]
      exact lt_min hk hd
    refine ⟨X, ?_, hXcard, ?_⟩
    · intro l hlX
      have hlNr := hXsub hlX
      simp only [Nr, Finset.mem_filter, Finset.mem_univ, true_and] at hlNr
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hrS, hlNr⟩
    · have hN_eq : neighbors edge S X = {r} := by
        ext r'
        simp only [neighbors, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hr'S, l, hlX, hlr'⟩
          have hlNr := hXsub hlX
          simp only [Nr, Finset.mem_filter, Finset.mem_univ, true_and] at hlNr
          exact huniq l hlNr r' hr'S hlr'
        · rintro rfl
          rcases hXne with ⟨l, hlX⟩
          have hlNr := hXsub hlX
          simp only [Nr, Finset.mem_filter, Finset.mem_univ, true_and] at hlNr
          exact ⟨hrS, l, hlX, hlNr⟩
      rw [hN_eq, Finset.card_singleton]

private def conflictSet {C n : ℕ} (edge : Edges C n) (r : Fin (C * n)) :
    Finset (Fin (C * n)) :=
  Finset.univ.filter fun r' => r' ≠ r ∧ ∃ l, edge l r = true ∧ edge l r' = true

private def ball {C n : ℕ} (edge : Edges C n) (r : Fin (C * n)) :
    Finset (Fin (C * n)) :=
  insert r (conflictSet edge r)

private lemma not_mem_conflictSet {C n : ℕ} (edge : Edges C n) (r : Fin (C * n)) :
    r ∉ conflictSet edge r := by
  simp [conflictSet]

private lemma mem_ball_symm {C n : ℕ} (edge : Edges C n) {r r' : Fin (C * n)} :
    r' ∈ ball edge r ↔ r ∈ ball edge r' := by
  simp only [ball, conflictSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨hne, l, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hne.symm, l, h2, h1⟩
  · rintro (rfl | ⟨hne, l, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hne.symm, l, h2, h1⟩

private lemma card_conflictSet_le {C n d : ℕ} (edge : Edges C n) (hbir : Biregular d edge)
    (r : Fin (C * n)) : (conflictSet edge r).card ≤ d * (C * d) := by
  classical
  have hsub : conflictSet edge r ⊆
      (Finset.univ.filter fun l : Fin n => edge l r = true).biUnion
        (fun l => Finset.univ.filter fun r' : Fin (C * n) => edge l r' = true) := by
    intro r' hr'
    simp only [conflictSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    rcases hr' with ⟨_, l, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  calc (conflictSet edge r).card
      ≤ ((Finset.univ.filter fun l : Fin n => edge l r = true).biUnion
          (fun l => Finset.univ.filter fun r' : Fin (C * n) => edge l r' = true)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n => edge l r = true),
          (Finset.univ.filter fun r' : Fin (C * n) => edge l r' = true).card :=
        Finset.card_biUnion_le
    _ = ∑ _l ∈ Finset.univ.filter (fun l : Fin n => edge l r = true), C * d := by
        refine Finset.sum_congr rfl fun l _ => (hbir.1 l)
    _ = d * (C * d) := by simp [hbir.2 r]

private lemma card_ball_le {C n d : ℕ} (edge : Edges C n) (hbir : Biregular d edge)
    (r : Fin (C * n)) : (ball edge r).card ≤ d * (C * d) + 1 := by
  rw [ball, Finset.card_insert_of_notMem (not_mem_conflictSet edge r)]
  have h := card_conflictSet_le edge hbir r
  omega

private lemma exists_disjoint_balls {C n d : ℕ} (edge : Edges C n) (hbir : Biregular d edge) :
    ∃ I : Finset (Fin (C * n)),
      (I : Set (Fin (C * n))).PairwiseDisjoint (ball edge) ∧
      C * n ≤ I.card * (d * (C * d) + 1) ^ 2 := by
  classical
  let P := Finset.univ.powerset.filter fun I : Finset (Fin (C * n)) =>
    (I : Set (Fin (C * n))).PairwiseDisjoint (ball edge)
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  rcases Finset.exists_max_image P Finset.card hPne with ⟨I, hIP, hImax⟩
  have hIdisj : (I : Set (Fin (C * n))).PairwiseDisjoint (ball edge) :=
    (Finset.mem_filter.mp hIP).2
  have hcover : (Finset.univ : Finset (Fin (C * n))) ⊆
      I.biUnion fun r => (ball edge r).biUnion fun y => ball edge y := by
    intro x _
    by_cases hxI : x ∈ I
    · exact Finset.mem_biUnion.mpr ⟨x, hxI,
        Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
    · have hnot : insert x I ∉ P := by
        intro hmem
        have hle := hImax (insert x I) hmem
        rw [Finset.card_insert_of_notMem hxI] at hle
        omega
      have hndisj : ¬ ((insert x I : Finset (Fin (C * n))) : Set (Fin (C * n))).PairwiseDisjoint
          (ball edge) := by
        intro h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)
      simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.coe_insert, Set.mem_insert_iff,
        Finset.mem_coe, ne_eq] at hndisj
      push Not at hndisj
      rcases hndisj with ⟨a, ha, b, hb, hab, hnd⟩
      have hxy : ∃ r ∈ I, ¬ Disjoint (ball edge x) (ball edge r) := by
        rcases ha with rfl | haI
        · rcases hb with rfl | hbI
          · exact absurd rfl hab
          · exact ⟨b, hbI, hnd⟩
        · rcases hb with rfl | hbI
          · exact ⟨a, haI, fun hd => hnd hd.symm⟩
          · exact absurd (hIdisj haI hbI hab) hnd
      rcases hxy with ⟨r, hrI, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨y, hyx, hyr⟩
      exact Finset.mem_biUnion.mpr ⟨r, hrI,
        Finset.mem_biUnion.mpr ⟨y, hyr, (mem_ball_symm edge).mp hyx⟩⟩
  refine ⟨I, hIdisj, ?_⟩
  have hcard1 : C * n ≤ (I.biUnion fun r => (ball edge r).biUnion fun y => ball edge y).card := by
    calc C * n = (Finset.univ : Finset (Fin (C * n))).card := by simp
      _ ≤ _ := Finset.card_le_card hcover
  have hcard2 : (I.biUnion fun r => (ball edge r).biUnion fun y => ball edge y).card ≤
      I.card * (d * (C * d) + 1) ^ 2 := by
    calc (I.biUnion fun r => (ball edge r).biUnion fun y => ball edge y).card
        ≤ ∑ r ∈ I, ((ball edge r).biUnion fun y => ball edge y).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ I, (d * (C * d) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          calc ((ball edge r).biUnion fun y => ball edge y).card
              ≤ ∑ y ∈ ball edge r, (ball edge y).card := Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ ball edge r, (d * (C * d) + 1) :=
                Finset.sum_le_sum fun y _ => card_ball_le edge hbir y
            _ = (ball edge r).card * (d * (C * d) + 1) := by simp
            _ ≤ (d * (C * d) + 1) * (d * (C * d) + 1) :=
                Nat.mul_le_mul_right _ (card_ball_le edge hbir r)
            _ = (d * (C * d) + 1) ^ 2 := (sq _).symm
      _ = I.card * (d * (C * d) + 1) ^ 2 := by simp
  exact hcard1.trans hcard2

private lemma card_good_single {C n k : ℕ} (hk : 1 ≤ k) (edge : Edges C n) (r : Fin (C * n)) :
    ((Finset.univ.powersetCard k).filter fun S : Finset (Fin (C * n)) =>
      r ∈ S ∧ Disjoint S (conflictSet edge r)).card =
      (C * n - (ball edge r).card).choose (k - 1) := by
  classical
  let A := (Finset.univ.powersetCard k).filter fun S : Finset (Fin (C * n)) =>
    r ∈ S ∧ Disjoint S (conflictSet edge r)
  let B := (Finset.univ \ ball edge r).powersetCard (k - 1)
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun S _ => S.erase r) ?_ ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rcases hS with ⟨hSk, hrS, hdisj⟩
      simp only [B, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_erase.mp hx with ⟨hxr, hxS⟩
        simp only [ball, Finset.mem_insert]
        rintro (rfl | hxc)
        · exact hxr rfl
        · exact Finset.disjoint_left.mp hdisj hxS hxc
      · rw [Finset.card_erase_of_mem hrS, hSk]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [A, Finset.mem_filter] at hS₁ hS₂
      have := congrArg (insert r) heq
      simpa [Finset.insert_erase hS₁.2.1, Finset.insert_erase hS₂.2.1] using this
    · intro T hT
      simp only [B, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hT
      rcases hT with ⟨hTsub, hTcard⟩
      have hrT : r ∉ T := fun h => (hTsub h) (Finset.mem_insert_self _ _)
      refine ⟨insert r T, ?_, Finset.erase_insert hrT⟩
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hrT, hTcard]; omega
      · rw [Finset.disjoint_left]
        intro x hx hxconf
        rcases Finset.mem_insert.mp hx with hxr | hxT
        · subst hxr; exact not_mem_conflictSet edge x hxconf
        · exact (hTsub hxT) (Finset.mem_insert_of_mem hxconf)
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

private lemma card_good_pair {C n k : ℕ} (hk : 2 ≤ k) (edge : Edges C n)
    {r₁ r₂ : Fin (C * n)} (hdisj_balls : Disjoint (ball edge r₁) (ball edge r₂)) :
    ((Finset.univ.powersetCard k).filter fun S : Finset (Fin (C * n)) =>
      (r₁ ∈ S ∧ Disjoint S (conflictSet edge r₁)) ∧
      (r₂ ∈ S ∧ Disjoint S (conflictSet edge r₂))).card =
      (C * n - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) := by
  classical
  have hr₁₂ : r₁ ≠ r₂ := by
    intro h; subst h
    exact (Finset.disjoint_left.mp hdisj_balls) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _)
  have hr₁_not_b₂ : r₁ ∉ ball edge r₂ :=
    Finset.disjoint_left.mp hdisj_balls (Finset.mem_insert_self _ _)
  have hr₂_not_b₁ : r₂ ∉ ball edge r₁ :=
    Finset.disjoint_right.mp hdisj_balls (Finset.mem_insert_self _ _)
  let A := (Finset.univ.powersetCard k).filter fun S : Finset (Fin (C * n)) =>
    (r₁ ∈ S ∧ Disjoint S (conflictSet edge r₁)) ∧
    (r₂ ∈ S ∧ Disjoint S (conflictSet edge r₂))
  let B := (Finset.univ \ (ball edge r₁ ∪ ball edge r₂)).powersetCard (k - 2)
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun S _ => (S.erase r₁).erase r₂) ?_ ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rcases hS with ⟨hSk, ⟨hr₁S, hd₁⟩, ⟨hr₂S, hd₂⟩⟩
      simp only [B, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_union, true_and]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_erase.mp hx with ⟨hxr₂, hx1⟩
        rcases Finset.mem_erase.mp hx1 with ⟨hxr₁, hxS⟩
        rintro (hx1 | hx2)
        · rcases Finset.mem_insert.mp hx1 with rfl | hxc
          · exact hxr₁ rfl
          · exact Finset.disjoint_left.mp hd₁ hxS hxc
        · rcases Finset.mem_insert.mp hx2 with rfl | hxc
          · exact hxr₂ rfl
          · exact Finset.disjoint_left.mp hd₂ hxS hxc
      · have hr₂_mem : r₂ ∈ S.erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, hr₂S⟩
        rw [Finset.card_erase_of_mem hr₂_mem, Finset.card_erase_of_mem hr₁S, hSk]
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [A, Finset.mem_filter] at hS₁ hS₂
      have hr₂_1 : r₂ ∈ S₁.erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, hS₁.2.2.1⟩
      have hr₂_2 : r₂ ∈ S₂.erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, hS₂.2.2.1⟩
      have h1 := congrArg (insert r₂) heq
      rw [Finset.insert_erase hr₂_1, Finset.insert_erase hr₂_2] at h1
      have h2 := congrArg (insert r₁) h1
      simpa [Finset.insert_erase hS₁.2.1.1, Finset.insert_erase hS₂.2.1.1] using h2
    · intro T hT
      simp only [B, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_union, true_and] at hT
      rcases hT with ⟨hTsub, hTcard⟩
      have hr₁T : r₁ ∉ T := fun h => (hTsub h) (Or.inl (Finset.mem_insert_self _ _))
      have hr₂T : r₂ ∉ T := fun h => (hTsub h) (Or.inr (Finset.mem_insert_self _ _))
      have hr₁_ins : r₁ ∉ insert r₂ T := by simp [hr₁₂, hr₁T]
      refine ⟨insert r₁ (insert r₂ T), ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, ⟨Finset.mem_insert_self _ _, ?_⟩,
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩⟩
        · rw [Finset.card_insert_of_notMem hr₁_ins, Finset.card_insert_of_notMem hr₂T, hTcard]
          omega
        · rw [Finset.disjoint_left]
          intro x hx hxc
          rcases Finset.mem_insert.mp hx with hxr | hx2
          · subst hxr; exact not_mem_conflictSet edge x hxc
          · rcases Finset.mem_insert.mp hx2 with rfl | hxT
            · exact hr₂_not_b₁ (Finset.mem_insert_of_mem hxc)
            · exact (hTsub hxT) (Or.inl (Finset.mem_insert_of_mem hxc))
        · rw [Finset.disjoint_left]
          intro x hx hxc
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hr₁_not_b₂ (Finset.mem_insert_of_mem hxc)
          · rcases Finset.mem_insert.mp hx2 with hxr | hxT
            · subst hxr; exact not_mem_conflictSet edge x hxc
            · exact (hTsub hxT) (Or.inr (Finset.mem_insert_of_mem hxc))
      · rw [Finset.erase_insert hr₁_ins, Finset.erase_insert hr₂T]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, Finset.card_union_of_disjoint hdisj_balls, Nat.sub_add_eq]

private noncomputable def factRatio (a m : ℕ) : ℝ :=
  (Nat.factorial a : ℝ) / (Nat.factorial (a - m) : ℝ)

private lemma factRatio_pos (a m : ℕ) : 0 < factRatio a m := by
  unfold factRatio
  positivity

private lemma factRatio_zero (a : ℕ) : factRatio a 0 = 1 := by
  simp [factRatio, Nat.factorial_ne_zero]

private lemma factRatio_succ {a m : ℕ} (hm : m + 1 ≤ a) :
    factRatio a (m + 1) = factRatio a m * ((a - m : ℕ) : ℝ) := by
  unfold factRatio
  have h1 : a - m = (a - (m + 1)) + 1 := by omega
  rw [h1, Nat.factorial_succ]
  push_cast
  have hpos : (Nat.factorial (a - (m + 1)) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma factRatio_bounds {a m : ℕ} (hm : m ≤ a) :
    ((a - m : ℕ) : ℝ) ^ m ≤ factRatio a m ∧ factRatio a m ≤ (a : ℝ) ^ m := by
  induction m with
  | zero => simp [factRatio_zero]
  | succ m ih =>
    have hm' : m ≤ a := Nat.le_of_succ_le hm
    rcases ih hm' with ⟨hlo, hhi⟩
    rw [factRatio_succ hm]
    have hsub : a - (m + 1) ≤ a - m := by omega
    have hsubR : ((a - (m + 1) : ℕ) : ℝ) ≤ ((a - m : ℕ) : ℝ) := by exact_mod_cast hsub
    have hleA : ((a - m : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a m
    constructor
    · calc ((a - (m + 1) : ℕ) : ℝ) ^ (m + 1)
          = ((a - (m + 1) : ℕ) : ℝ) ^ m * ((a - (m + 1) : ℕ) : ℝ) := pow_succ _ _
        _ ≤ ((a - m : ℕ) : ℝ) ^ m * ((a - m : ℕ) : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hsubR m) hsubR
              (by positivity) (by positivity)
        _ ≤ factRatio a m * ((a - m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hlo (by positivity)
    · calc factRatio a m * ((a - m : ℕ) : ℝ)
          ≤ (a : ℝ) ^ m * (a : ℝ) :=
            mul_le_mul hhi hleA (by positivity) (by positivity)
        _ = (a : ℝ) ^ (m + 1) := (pow_succ _ _).symm

private lemma factRatio_mono {a b m : ℕ} (hm : m ≤ a) (hab : a ≤ b) :
    factRatio a m ≤ factRatio b m := by
  induction m with
  | zero => simp [factRatio_zero]
  | succ m ih =>
    have hmb : m + 1 ≤ b := hm.trans hab
    rw [factRatio_succ hm, factRatio_succ hmb]
    have hsub : ((a - m : ℕ) : ℝ) ≤ ((b - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hab m
    exact mul_le_mul (ih (Nat.le_of_succ_le hm)) hsub (by positivity)
      (factRatio_pos _ _).le

private lemma choose_cast_eq {a b : ℕ} (hb : b ≤ a) :
    (a.choose b : ℝ) = (Nat.factorial a : ℝ) / ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) := by
  have h : (a.choose b : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ) =
      (Nat.factorial a : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have h1 : (Nat.factorial b : ℝ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (a - b) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  linarith

private lemma choose_single_lower {N k D : ℕ} (hk : 1 ≤ k) (hND : k + D ≤ N) (hN : 0 < N) :
    ((k : ℝ) / (N : ℝ)) * (((N - k - D : ℕ) : ℝ) / (N : ℝ)) ^ D ≤
      ((N - 1 - D).choose (k - 1) : ℝ) / (N.choose k : ℝ) := by
  have hkN : k ≤ N := by omega
  have hsub1 : k - 1 ≤ N - 1 - D := by omega
  rw [choose_cast_eq hsub1, choose_cast_eq hkN]
  have h1 : N - 1 - D - (k - 1) = N - k - D := by omega
  rw [h1]
  have hN_eq : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
    have : N = (N - 1) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast
    rfl
  have hk_eq : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    have : k = (k - 1) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast
    rfl
  have hsimp : (Nat.factorial (N - 1 - D) : ℝ) / ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (N - k - D) : ℝ)) /
      ((Nat.factorial N : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ))) =
      ((k : ℝ) / (N : ℝ)) * (factRatio (N - k) D / factRatio (N - 1) D) := by
    unfold factRatio
    have hA : N - k - D = (N - k) - D := by omega
    have hB : N - 1 - D = (N - 1) - D := by omega
    rw [← hA, ← hB, hN_eq, hk_eq]
    have hp1 : (Nat.factorial (k - 1) : ℝ) ≠ 0 := by positivity
    have hp2 : (Nat.factorial (N - k - D) : ℝ) ≠ 0 := by positivity
    have hp3 : (Nat.factorial (N - 1) : ℝ) ≠ 0 := by positivity
    have hp4 : (Nat.factorial (N - k) : ℝ) ≠ 0 := by positivity
    have hp5 : (N : ℝ) ≠ 0 := by positivity
    have hp6 : (k : ℝ) ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3, hp4, hp5, hp6]
  rw [hsimp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlo := (factRatio_bounds (a := N - k) (m := D) (by omega)).1
  have hhi := (factRatio_bounds (a := N - 1) (m := D) (by omega)).2
  have hhi' : factRatio (N - 1) D ≤ (N : ℝ) ^ D := by
    refine hhi.trans (pow_le_pow_left₀ (by positivity) ?_ D)
    exact_mod_cast Nat.sub_le N 1
  rw [div_pow]
  have h_inv : (1 : ℝ) / (N : ℝ) ^ D ≤ 1 / factRatio (N - 1) D :=
    one_div_le_one_div_of_le (factRatio_pos _ _) hhi'
  calc (((N - k - D : ℕ) : ℝ) ^ D / (N : ℝ) ^ D)
      = ((N - k - D : ℕ) : ℝ) ^ D * (1 / (N : ℝ) ^ D) := div_eq_mul_one_div _ _
    _ ≤ factRatio (N - k) D * (1 / factRatio (N - 1) D) :=
        mul_le_mul hlo h_inv (by positivity) (factRatio_pos _ _).le
    _ = factRatio (N - k) D / factRatio (N - 1) D := (div_eq_mul_one_div _ _).symm

private lemma choose_pair_upper {N k D m₁ m₂ : ℕ} (hk : 2 ≤ k) (hm₁ : m₁ ≤ D) (hm₂ : m₂ ≤ D)
    (hND : k + 2 * D + 2 ≤ N) :
    (N.choose k : ℝ) * ((N - 2 - m₁ - m₂).choose (k - 2) : ℝ) ≤
      ((N : ℝ) / ((N - 2 - 2 * D : ℕ) : ℝ)) ^ (D + 1) *
        (((N - 1 - m₁).choose (k - 1) : ℝ) * ((N - 1 - m₂).choose (k - 1) : ℝ)) := by
  have hkN : k ≤ N := by omega
  have h1 : k - 1 ≤ N - 1 - m₁ := by omega
  have h2 : k - 1 ≤ N - 1 - m₂ := by omega
  have h12 : k - 2 ≤ N - 2 - m₁ - m₂ := by omega
  rw [choose_cast_eq hkN, choose_cast_eq h12, choose_cast_eq h1, choose_cast_eq h2]
  have hs1 : N - 1 - m₁ - (k - 1) = N - k - m₁ := by omega
  have hs2 : N - 1 - m₂ - (k - 1) = N - k - m₂ := by omega
  have hs12 : N - 2 - m₁ - m₂ - (k - 2) = N - k - m₁ - m₂ := by omega
  rw [hs1, hs2, hs12]
  have hk_eq : (Nat.factorial k : ℝ) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (Nat.factorial (k - 2) : ℝ) := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hk2 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.factorial_succ, hk2, Nat.factorial_succ]
    push_cast
    ring
  have hk1_eq : (Nat.factorial (k - 1) : ℝ) = ((k - 1 : ℕ) : ℝ) * (Nat.factorial (k - 2) : ℝ) := by
    have hk2 : k - 1 = (k - 2) + 1 := by omega
    rw [hk2, Nat.factorial_succ]
    push_cast
    rfl
  have hLHS_eq :
      ((Nat.factorial N : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ))) *
      ((Nat.factorial (N - 2 - m₁ - m₂) : ℝ) /
        ((Nat.factorial (k - 2) : ℝ) * (Nat.factorial (N - k - m₁ - m₂) : ℝ))) =
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁)) *
        (factRatio (N - k - m₁) m₂ / factRatio (N - k) m₂) *
      (((Nat.factorial (N - 1 - m₁) : ℝ) /
          ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (N - k - m₁) : ℝ))) *
        ((Nat.factorial (N - 1 - m₂) : ℝ) /
          ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (N - k - m₂) : ℝ)))) := by
    unfold factRatio
    have ha1 : N - (1 + m₁) = N - 1 - m₁ := by omega
    have ha2 : N - 1 - m₂ - (1 + m₁) = N - 2 - m₁ - m₂ := by omega
    have ha3 : N - k - m₁ - m₂ = (N - k - m₁) - m₂ := by omega
    have ha4 : N - k - m₂ = (N - k) - m₂ := by omega
    rw [ha1, ha2, ← ha3, ← ha4, hk_eq, hk1_eq]
    have hp1 : (Nat.factorial (k - 2) : ℝ) ≠ 0 := by positivity
    have hp2 : (Nat.factorial (N - k) : ℝ) ≠ 0 := by positivity
    have hp3 : (Nat.factorial (N - k - m₁ - m₂) : ℝ) ≠ 0 := by positivity
    have hp4 : (Nat.factorial (N - 1 - m₁) : ℝ) ≠ 0 := by positivity
    have hp5 : (Nat.factorial (N - 1 - m₂) : ℝ) ≠ 0 := by positivity
    have hp6 : (Nat.factorial (N - k - m₁) : ℝ) ≠ 0 := by positivity
    have hp7 : (Nat.factorial (N - k - m₂) : ℝ) ≠ 0 := by positivity
    have hp8 : (Nat.factorial (N - 2 - m₁ - m₂) : ℝ) ≠ 0 := by positivity
    have hp9 : (k : ℝ) ≠ 0 := by positivity
    have hp10 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < k - 1 := by omega
      positivity
    field_simp [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10]
  rw [hLHS_eq]
  have hfac1 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le k 1
  have hfac3 : factRatio (N - k - m₁) m₂ / factRatio (N - k) m₂ ≤ 1 := by
    rw [div_le_one (factRatio_pos _ _)]
    exact factRatio_mono (by omega) (Nat.sub_le _ _)
  have hfac2 : factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁) ≤
      ((N : ℝ) / ((N - 2 - 2 * D : ℕ) : ℝ)) ^ (D + 1) := by
    have hnum := (factRatio_bounds (a := N) (m := 1 + m₁) (by omega)).2
    have hden := (factRatio_bounds (a := N - 1 - m₂) (m := 1 + m₁) (by omega)).1
    have hden' : ((N - 2 - 2 * D : ℕ) : ℝ) ^ (1 + m₁) ≤ factRatio (N - 1 - m₂) (1 + m₁) := by
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ (1 + m₁)) hden
      exact_mod_cast (by omega : N - 2 - 2 * D ≤ N - 1 - m₂ - (1 + m₁))
    have hpos_den : (0 : ℝ) < ((N - 2 - 2 * D : ℕ) : ℝ) ^ (1 + m₁) := by
      have : 0 < N - 2 - 2 * D := by omega
      positivity
    have hdiv_le : factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁) ≤
        ((N : ℝ) / ((N - 2 - 2 * D : ℕ) : ℝ)) ^ (1 + m₁) := by
      rw [div_pow]
      calc factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁)
          ≤ (N : ℝ) ^ (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁) :=
            div_le_div_of_nonneg_right hnum (factRatio_pos _ _).le
        _ ≤ (N : ℝ) ^ (1 + m₁) / ((N - 2 - 2 * D : ℕ) : ℝ) ^ (1 + m₁) :=
            div_le_div_of_nonneg_left (by positivity) hpos_den hden'
    refine hdiv_le.trans (pow_le_pow_right₀ ?_ (by omega))
    have hpos0 : 0 < N - 2 - 2 * D := by omega
    rw [one_le_div (by positivity)]
    exact_mod_cast (by omega : N - 2 - 2 * D ≤ N)
  have hprod_le :
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁)) *
        (factRatio (N - k - m₁) m₂ / factRatio (N - k) m₂) ≤
      ((N : ℝ) / ((N - 2 - 2 * D : ℕ) : ℝ)) ^ (D + 1) := by
    calc (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁)) *
          (factRatio (N - k - m₁) m₂ / factRatio (N - k) m₂)
        ≤ 1 * (factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (div_nonneg (factRatio_pos _ _).le
            (factRatio_pos _ _).le)) hfac3 (div_nonneg (factRatio_pos _ _).le
            (factRatio_pos _ _).le) (mul_nonneg zero_le_one (div_nonneg (factRatio_pos _ _).le
            (factRatio_pos _ _).le))
      _ = factRatio N (1 + m₁) / factRatio (N - 1 - m₂) (1 + m₁) := by ring
      _ ≤ ((N : ℝ) / ((N - 2 - 2 * D : ℕ) : ℝ)) ^ (D + 1) := hfac2
  exact mul_le_mul_of_nonneg_right hprod_le (by positivity)

private lemma pow_one_add_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m - 1 ≤ ((m * 2 ^ m : ℕ) : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 1 + x ≤ 2 := by linarith
    have hpow : (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) h1x m
    calc (1 + x) ^ (m + 1) - 1
        = ((1 + x) ^ m - 1) * (1 + x) + x := by ring
      _ ≤ ((m * 2 ^ m : ℕ) : ℝ) * x * 2 + x := by
          have h1 : ((1 + x) ^ m - 1) * (1 + x) ≤ ((m * 2 ^ m : ℕ) : ℝ) * x * 2 := by
            refine mul_le_mul ih h1x (by linarith) (by positivity)
          linarith
      _ = (((m * 2 ^ m) * 2 + 1 : ℕ) : ℝ) * x := by push_cast; ring
      _ ≤ (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) * x := by
          refine mul_le_mul_of_nonneg_right ?_ hx0
          have hle : m * 2 ^ m * 2 + 1 ≤ (m + 1) * 2 ^ (m + 1) := by
            rw [pow_succ]
            have hpow1 : 1 ≤ 2 ^ m * 2 := by
              have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
              omega
            have hmul_eq : (m + 1) * (2 ^ m * 2) = m * 2 ^ m * 2 + 2 ^ m * 2 := by ring
            omega
          exact_mod_cast hle

private lemma chebyshev_zero_bound {α β : Type*} (Ω : Finset α) (I : Finset β)
    (X : α → β → ℝ) (_hX01 : ∀ s ∈ Ω, ∀ r ∈ I, X s r = 0 ∨ X s r = 1) :
    let W : ℝ := (Ω.card : ℝ)
    let Z : α → ℝ := fun s => ∑ r ∈ I, X s r
    let E : ℝ := ∑ s ∈ Ω, Z s
    ((Ω.filter fun s => Z s = 0).card : ℝ) * E ^ 2 ≤
      W ^ 2 * (∑ s ∈ Ω, Z s ^ 2) - W * E ^ 2 := by
  intro W Z E
  have hsum_sq : ∑ s ∈ Ω, (W * Z s - E) ^ 2 = W ^ 2 * (∑ s ∈ Ω, Z s ^ 2) - W * E ^ 2 := by
    have hexp : ∀ s ∈ Ω, (W * Z s - E) ^ 2 = W ^ 2 * Z s ^ 2 - 2 * W * E * Z s + E ^ 2 := by
      intro s _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ s ∈ Ω, W ^ 2 * Z s ^ 2 = W ^ 2 * ∑ s ∈ Ω, Z s ^ 2 := by rw [← Finset.mul_sum]
    have hs2 : ∑ s ∈ Ω, 2 * W * E * Z s = 2 * W * E * E := by
      rw [← Finset.mul_sum]
    have hs3 : ∑ _s ∈ Ω, E ^ 2 = W * E ^ 2 := by simp [W]
    rw [hs1, hs2, hs3]
    ring
  rw [← hsum_sq]
  calc ((Ω.filter fun s => Z s = 0).card : ℝ) * E ^ 2
      = ∑ _s ∈ Ω.filter (fun s => Z s = 0), E ^ 2 := by simp
    _ = ∑ s ∈ Ω.filter (fun s => Z s = 0), (W * Z s - E) ^ 2 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs0 : Z s = 0 := (Finset.mem_filter.mp hs).2
        simp [hs0]
    _ ≤ ∑ s ∈ Ω, (W * Z s - E) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

private lemma filter_card_add_neg {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1]
  simp

end OMA.S_mo_371370_proof

open OMA.S_mo_371370 OMA.S_mo_371370_proof

theorem OMA.solution : type_of% @OMA.S_mo_371370.main := by
  classical
  intro C d hC hd ε hε
  let D : ℕ := d * (C * d)
  let M : ℕ := 2 * D + 2
  let c0 : ℝ := 1 / ((8 * (C : ℝ)) * (2 : ℝ) ^ D)
  let α : ℝ := (C : ℝ) * c0 / ((D + 1 : ℕ) : ℝ) ^ 2
  let C2 : ℝ := ((D + 1) * 2 ^ (D + 1) : ℕ) * (2 * (M : ℝ) / (C : ℝ))
  have hc0_pos : 0 < c0 := by positivity
  have hα_pos : 0 < α := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((1 / α + C2) / ε)
  let N1 : ℕ := max (max 8 (4 * D + 4 * M + 8)) (N0 + 1)
  rw [eventually_atTop]
  refine ⟨N1, fun n hn edge hbir => ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnM : 4 * D + 4 * M + 8 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : (N0 : ℝ) < (n : ℝ) := by
    have : N0 < n := by
      have := le_trans (le_max_right _ _) hn
      omega
    exact_mod_cast this
  let k : ℕ := n / 4
  let N : ℕ := C * n
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hCN : n ≤ N := Nat.le_mul_of_pos_left n hC
  have hND : k + 2 * D + 2 ≤ N := by
    have hk_le : 4 * k ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 4
    omega
  have hN_pos : 0 < N := by omega
  have hN_2M : 2 * M ≤ N := by
    have : M = 2 * D + 2 := rfl
    omega
  have hN_sub_pos : 0 < N - M := by omega
  obtain ⟨I, hIdisj, hIcard⟩ := exists_disjoint_balls edge hbir
  let Ω : Finset (Finset (Fin (C * n))) := Finset.univ.powersetCard k
  let W : ℝ := (Ω.card : ℝ)
  have hW_eq : Ω.card = N.choose k := by
    simp [Ω, Finset.card_powersetCard, N]
  have hW_pos : 0 < W := by
    rw [show W = (Ω.card : ℝ) from rfl, hW_eq]
    exact_mod_cast Nat.choose_pos (by omega)
  let X : Finset (Fin (C * n)) → Fin (C * n) → ℝ := fun S r =>
    if r ∈ S ∧ Disjoint S (conflictSet edge r) then 1 else 0
  let Z : Finset (Fin (C * n)) → ℝ := fun S => ∑ r ∈ I, X S r
  let E : ℝ := ∑ S ∈ Ω, Z S
  have hX01 : ∀ S ∈ Ω, ∀ r ∈ I, X S r = 0 ∨ X S r = 1 := fun S _ r _ => by
    dsimp [X]; split_ifs <;> simp
  have hE_r_eq : ∀ r : Fin (C * n),
      (∑ S ∈ Ω, X S r) = ((N - (ball edge r).card).choose (k - 1) : ℝ) := by
    intro r
    have : (∑ S ∈ Ω, X S r) =
        ((Ω.filter fun S => r ∈ S ∧ Disjoint S (conflictSet edge r)).card : ℝ) := by
      dsimp [X]
      rw [Finset.sum_boole]
    rw [this]
    exact_mod_cast card_good_single hk1 edge r
  have hE_eq : E = ∑ r ∈ I, ((N - (ball edge r).card).choose (k - 1) : ℝ) := by
    dsimp [E, Z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => hE_r_eq r
  have hE_r_lower : ∀ r : Fin (C * n),
      c0 * W ≤ ((N - (ball edge r).card).choose (k - 1) : ℝ) := by
    intro r
    have hball : (ball edge r).card ≤ D + 1 := card_ball_le edge hbir r
    have hmono : (N - 1 - D).choose (k - 1) ≤ (N - (ball edge r).card).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    have hmonoR : ((N - 1 - D).choose (k - 1) : ℝ) ≤
        ((N - (ball edge r).card).choose (k - 1) : ℝ) := by exact_mod_cast hmono
    refine le_trans ?_ hmonoR
    have hcl := choose_single_lower hk1 (N := N) (k := k) (D := D) (by omega) hN_pos
    have hk_lower : (n : ℝ) / 8 ≤ (k : ℝ) := by
      have : n ≤ 8 * k := by omega
      have : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast this
      linarith
    have hN_half : (N : ℝ) / 2 ≤ ((N - k - D : ℕ) : ℝ) := by
      have h1 : N ≤ 2 * (N - k - D) := by
        have hk_le : 4 * k ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 4
        have hCn : n ≤ N := hCN
        omega
      have : (N : ℝ) ≤ 2 * ((N - k - D : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hc0_le : c0 ≤ ((k : ℝ) / (N : ℝ)) * (((N - k - D : ℕ) : ℝ) / (N : ℝ)) ^ D := by
      have hkN : 1 / (8 * (C : ℝ)) ≤ (k : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hN_cast : (N : ℝ) = (C : ℝ) * (n : ℝ) := by push_cast [N]; rfl
        rw [hN_cast]
        nlinarith
      have hhalf : (1 / 2 : ℝ) ^ D ≤ (((N - k - D : ℕ) : ℝ) / (N : ℝ)) ^ D := by
        refine pow_le_pow_left₀ (by positivity) ?_ D
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc c0 = (1 / (8 * (C : ℝ))) * (1 / 2 : ℝ) ^ D := by
            dsimp [c0]; rw [one_div_pow]; ring
        _ ≤ ((k : ℝ) / (N : ℝ)) * (((N - k - D : ℕ) : ℝ) / (N : ℝ)) ^ D :=
            mul_le_mul hkN hhalf (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hc0_le.trans hcl) hW_pos.le
    rw [show (N.choose k : ℝ) = W from by dsimp [W]; exact_mod_cast hW_eq.symm] at hmul
    rwa [div_mul_cancel₀ _ hW_pos.ne'] at hmul
  have hE_lower : α * (n : ℝ) * W ≤ E := by
    rw [hE_eq]
    calc α * (n : ℝ) * W
        = ((C * n : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) ^ 2 * (c0 * W) := by
          dsimp [α]; push_cast; ring
      _ ≤ (I.card : ℝ) * (c0 * W) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          exact_mod_cast hIcard
      _ = ∑ _r ∈ I, c0 * W := by simp
      _ ≤ ∑ r ∈ I, ((N - (ball edge r).card).choose (k - 1) : ℝ) :=
          Finset.sum_le_sum fun r _ => hE_r_lower r
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity) hE_lower
  have hZ2_sum :
      ∑ S ∈ Ω, Z S ^ 2 = E + ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
        ((N - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) : ℝ) := by
    have hZ2 : ∀ S ∈ Ω, Z S ^ 2 = Z S + ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁, X S r₁ * X S r₂ := by
      intro S hS
      dsimp [Z]
      rw [sq, Finset.sum_mul]
      have hinner : ∀ r₁ ∈ I, X S r₁ * (∑ r₂ ∈ I, X S r₂) =
          X S r₁ + ∑ r₂ ∈ I.erase r₁, X S r₁ * X S r₂ := by
        intro r₁ hr₁
        rw [Finset.mul_sum, ← Finset.add_sum_erase I (fun r₂ => X S r₁ * X S r₂) hr₁]
        rcases hX01 S hS r₁ hr₁ with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hZ2, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr₁₂ : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂).1.symm
    have hr₂I : r₂ ∈ I := Finset.erase_subset _ _ hr₂
    have hdisj_b : Disjoint (ball edge r₁) (ball edge r₂) := hIdisj hr₁ hr₂I hr₁₂
    have hprod : (∑ S ∈ Ω, X S r₁ * X S r₂) =
        ((Ω.filter fun S => (r₁ ∈ S ∧ Disjoint S (conflictSet edge r₁)) ∧
          (r₂ ∈ S ∧ Disjoint S (conflictSet edge r₂))).card : ℝ) := by
      have hite : ∀ S, X S r₁ * X S r₂ =
          if (r₁ ∈ S ∧ Disjoint S (conflictSet edge r₁)) ∧
             (r₂ ∈ S ∧ Disjoint S (conflictSet edge r₂)) then (1 : ℝ) else 0 := by
        intro S
        dsimp [X]
        split_ifs <;> simp_all
      simp_rw [hite]
      rw [Finset.sum_boole]
    rw [hprod]
    exact_mod_cast card_good_pair hk2 edge hdisj_b
  have hratio_pow : ((N : ℝ) / ((N - M : ℕ) : ℝ)) ^ (D + 1) ≤ 1 + C2 / (n : ℝ) := by
    have hN_cast : (N : ℝ) = (C : ℝ) * (n : ℝ) := by push_cast [N]; rfl
    have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by exact_mod_cast hN_sub_pos
    have hNM_eq : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := by
      have : M ≤ N := by omega
      exact Nat.cast_sub this
    have hdiv_eq : (N : ℝ) / ((N - M : ℕ) : ℝ) = 1 + (M : ℝ) / ((N - M : ℕ) : ℝ) := by
      have hNM_ne : (N : ℝ) - (M : ℝ) ≠ 0 := by rw [← hNM_eq]; exact hNM_pos.ne'
      rw [hNM_eq]
      field_simp [hNM_ne]
      ring
    have hx_le : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hNM_pos (by positivity)]
      rw [hNM_eq]
      have hMN : 2 * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_2M
      nlinarith
    have hx_le1 : 2 * (M : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hN_2M
    calc ((N : ℝ) / ((N - M : ℕ) : ℝ)) ^ (D + 1)
        = (1 + (M : ℝ) / ((N - M : ℕ) : ℝ)) ^ (D + 1) := by rw [hdiv_eq]
      _ ≤ (1 + 2 * (M : ℝ) / (N : ℝ)) ^ (D + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (D + 1)
      _ ≤ 1 + (((D + 1) * 2 ^ (D + 1) : ℕ) : ℝ) * (2 * (M : ℝ) / (N : ℝ)) := by
          have := pow_one_add_sub_one_le (x := 2 * (M : ℝ) / (N : ℝ))
            (by positivity) hx_le1 (D + 1)
          linarith
      _ = 1 + C2 / (n : ℝ) := by
          dsimp [C2]
          rw [hN_cast]
          ring
  have hpair_upper : ∀ r₁ ∈ I, ∀ r₂ ∈ I.erase r₁,
      W * ((N - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) : ℝ) ≤
        (1 + C2 / (n : ℝ)) *
          (((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
            ((N - (ball edge r₂).card).choose (k - 1) : ℝ)) := by
    intro r₁ _ r₂ _
    have hm1 : (ball edge r₁).card - 1 ≤ D := by
      have := card_ball_le edge hbir r₁
      omega
    have hm2 : (ball edge r₂).card - 1 ≤ D := by
      have := card_ball_le edge hbir r₂
      omega
    have hb1 : 1 ≤ (ball edge r₁).card := by
      rw [ball]; simp
    have hb2 : 1 ≤ (ball edge r₂).card := by
      rw [ball]; simp
    have hcp := choose_pair_upper (N := N) (k := k) (D := D)
      (m₁ := (ball edge r₁).card - 1) (m₂ := (ball edge r₂).card - 1) hk2 hm1 hm2 hND
    have he1 : N - 1 - ((ball edge r₁).card - 1) = N - (ball edge r₁).card := by omega
    have he2 : N - 1 - ((ball edge r₂).card - 1) = N - (ball edge r₂).card := by omega
    have he12 : N - 2 - ((ball edge r₁).card - 1) - ((ball edge r₂).card - 1) =
        N - (ball edge r₁).card - (ball edge r₂).card := by omega
    have heM : N - 2 - 2 * D = N - M := by dsimp [M]; omega
    rw [he1, he2, he12, heM, show (N.choose k : ℝ) = W from by dsimp [W]; exact_mod_cast hW_eq.symm] at hcp
    refine hcp.trans ?_
    refine mul_le_mul_of_nonneg_right hratio_pow (by positivity)
  have hvar_bound :
      W ^ 2 * (∑ S ∈ Ω, Z S ^ 2) - W * E ^ 2 ≤
        W ^ 2 * E + W * (C2 / (n : ℝ)) * E ^ 2 := by
    rw [hZ2_sum, mul_add]
    have hsum_pair :
        W ^ 2 * ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
          ((N - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) : ℝ) ≤
        W * (1 + C2 / (n : ℝ)) *
          ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
            ((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
              ((N - (ball edge r₂).card).choose (k - 1) : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r₁ hr₁ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r₂ hr₂ => ?_
      have hp := hpair_upper r₁ hr₁ r₂ hr₂
      calc W ^ 2 * ((N - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) : ℝ)
          = W * (W * ((N - (ball edge r₁).card - (ball edge r₂).card).choose (k - 2) : ℝ)) := by ring
        _ ≤ W * ((1 + C2 / (n : ℝ)) *
              (((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
                ((N - (ball edge r₂).card).choose (k - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hp hW_pos.le
        _ = W * (1 + C2 / (n : ℝ)) *
              (((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
                ((N - (ball edge r₂).card).choose (k - 1) : ℝ)) := by ring
    have hsum_le_E2 :
        ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
          ((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
            ((N - (ball edge r₂).card).choose (k - 1) : ℝ) ≤ E ^ 2 := by
      rw [hE_eq, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun r₁ hr₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
    have hcomb :
        W * (1 + C2 / (n : ℝ)) *
          ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
            ((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
              ((N - (ball edge r₂).card).choose (k - 1) : ℝ) - W * E ^ 2 ≤
          W * (C2 / (n : ℝ)) * E ^ 2 := by
      have h1 : W * (1 + C2 / (n : ℝ)) *
          ∑ r₁ ∈ I, ∑ r₂ ∈ I.erase r₁,
            ((N - (ball edge r₁).card).choose (k - 1) : ℝ) *
              ((N - (ball edge r₂).card).choose (k - 1) : ℝ) ≤
          W * (1 + C2 / (n : ℝ)) * E ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le_E2 (by positivity)
      linarith
    linarith
  have hcheb := chebyshev_zero_bound Ω I X hX01
  change ((Ω.filter fun S => Z S = 0).card : ℝ) * E ^ 2 ≤
      W ^ 2 * (∑ S ∈ Ω, Z S ^ 2) - W * E ^ 2 at hcheb
  have hzero_le : ((Ω.filter fun S => Z S = 0).card : ℝ) * E ^ 2 ≤
      W ^ 2 * E + W * (C2 / (n : ℝ)) * E ^ 2 := hcheb.trans hvar_bound
  have hzero_frac : ((Ω.filter fun S => Z S = 0).card : ℝ) / W < ε := by
    have hdiv1 : ((Ω.filter fun S => Z S = 0).card : ℝ) / W ≤
        W / E + C2 / (n : ℝ) := by
      have hWE2 : 0 < W * E ^ 2 := by positivity
      rw [div_le_iff₀ hW_pos]
      have hmul := div_le_div_of_nonneg_right hzero_le (sq_nonneg E)
      have hE2_ne : E ^ 2 ≠ 0 := (pow_pos hE_pos 2).ne'
      calc ((Ω.filter fun S => Z S = 0).card : ℝ)
          = ((Ω.filter fun S => Z S = 0).card : ℝ) * E ^ 2 / E ^ 2 := by
            field_simp [hE2_ne]
        _ ≤ (W ^ 2 * E + W * (C2 / (n : ℝ)) * E ^ 2) / E ^ 2 := hmul
        _ = (W / E + C2 / (n : ℝ)) * W := by
            field_simp [hE_pos.ne', hE2_ne]
    have hWE : W / E ≤ 1 / (α * (n : ℝ)) := by
      rw [div_le_div_iff₀ hE_pos (by positivity)]
      calc W * (α * (n : ℝ)) = α * (n : ℝ) * W := by ring
        _ ≤ E := hE_lower
        _ = 1 * E := (one_mul E).symm
    have hsum_eps : 1 / (α * (n : ℝ)) + C2 / (n : ℝ) < ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : 1 / (α * (n : ℝ)) + C2 / (n : ℝ) = (1 / α + C2) / (n : ℝ) := by
        calc 1 / (α * (n : ℝ)) + C2 / (n : ℝ)
            = (1 / α) / (n : ℝ) + C2 / (n : ℝ) := by ring
          _ = (1 / α + C2) / (n : ℝ) := (add_div _ _ _).symm
      rw [h1, div_lt_iff₀ hn_pos]
      have hN0' : (1 / α + C2) / ε < (n : ℝ) := lt_trans hN0 hn0
      linarith [(div_lt_iff₀ hε).mp hN0']
    linarith
  have hsharp_cover :
      Ω.filter (fun S => ¬ SharpExpansion d edge S) ⊆ Ω.filter (fun S => Z S = 0) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSΩ, hnsharp⟩
    refine Finset.mem_filter.mpr ⟨hSΩ, ?_⟩
    by_contra hZne
    have hsum_ne : ∃ r ∈ I, X S r ≠ 0 := by
      by_contra h
      push Not at h
      exact hZne (Finset.sum_eq_zero h)
    rcases hsum_ne with ⟨r, hrI, hrne⟩
    have hgood : r ∈ S ∧ Disjoint S (conflictSet edge r) := by
      dsimp [X] at hrne
      split_ifs at hrne with h
      · exact h
      · exact absurd rfl hrne
    refine hnsharp (isolated_star_sharp (by omega) edge hbir S ⟨r, hgood.1, ?_⟩)
    intro l hlr r' hr'S hlr'
    by_contra hne
    have hconf : r' ∈ conflictSet edge r := by
      simp only [conflictSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, l, hlr, hlr'⟩
    exact Finset.disjoint_left.mp hgood.2 hr'S hconf
  have hcard_split :
      (Ω.filter fun S => SharpExpansion d edge S).card +
        (Ω.filter fun S => ¬ SharpExpansion d edge S).card = Ω.card :=
    filter_card_add_neg Ω (fun S => SharpExpansion d edge S)
  have hcard_le : (Ω.filter fun S => ¬ SharpExpansion d edge S).card ≤
      (Ω.filter fun S => Z S = 0).card := Finset.card_le_card hsharp_cover
  have hsucc_eq : successFraction d edge =
      ((Ω.filter fun S => SharpExpansion d edge S).card : ℝ) / W := by
    unfold successFraction
    refine congrArg₂ (· / ·) ?_ (by dsimp [W]; exact_mod_cast hW_eq.symm)
    congr 1
  rw [hsucc_eq]
  have hsplitR : ((Ω.filter fun S => SharpExpansion d edge S).card : ℝ) +
      ((Ω.filter fun S => ¬ SharpExpansion d edge S).card : ℝ) = W := by
    dsimp [W]
    exact_mod_cast hcard_split
  have hleR : ((Ω.filter fun S => ¬ SharpExpansion d edge S).card : ℝ) ≤
      ((Ω.filter fun S => Z S = 0).card : ℝ) := by exact_mod_cast hcard_le
  rw [lt_div_iff₀ hW_pos]
  have hzf : ((Ω.filter fun S => Z S = 0).card : ℝ) < ε * W := (div_lt_iff₀ hW_pos).mp hzero_frac
  linarith

