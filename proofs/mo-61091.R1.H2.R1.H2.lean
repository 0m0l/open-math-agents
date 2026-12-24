import OMAReductions.R_mo_61091_R1_H2_R1
import Mathlib

/-!
# Bipartite edge allocation for bounded induced-edge graphs

Given a bipartite edge relation `E : X → X → Prop` on `X × X` such that every finite
subset `F : Finset X` induces at most `L * |F|` edges (`L < ⊤`), we choose an integer
`k > L` and allocate each edge `(s, t)` either to its left endpoint `s` or to its right
endpoint `t` so that every endpoint receives at most `k` edges.

For any finite subset `U : Finset X`, Hall's marriage theorem produces a valid allocation
on `U × U` using `k` slots per vertex in `U ⊔ U`. Viewing allocations on `X × X` as
elements of the compact product space `X × X → Bool`, each finite condition `U` defines
a nonempty closed subset and the family is directed downwards under `U₁ ∪ U₂`, so
compactness yields a global allocation `R`.
-/

namespace OMA.P_mo_61091_R1_H2_R1_H2
open Classical

private lemma exists_finite_allocation {X : Type} (E : X → X → Prop) (k : ℕ) (hk : 0 < k)
    (hcard_bound : ∀ F : Finset X,
      ((F ×ˢ F).filter (fun p : X × X => E p.1 p.2)).card ≤ F.card * k)
    (U : Finset X) :
    ∃ R : X × X → Bool,
      (∀ s ∈ U, (U.filter (fun t => E s t ∧ R (s, t) = true)).card ≤ k) ∧
      (∀ t ∈ U, (U.filter (fun s => E s t ∧ R (s, t) = false)).card ≤ k) := by
  classical
  let ι := { p : X × X // p ∈ U ×ˢ U ∧ E p.1 p.2 }
  have : Finite ι := Set.Finite.to_subtype ((U ×ˢ U).finite_toSet.subset fun _ hp => hp.1)
  let slots (e : ι) : Finset ((X ⊕ X) × Fin k) :=
    (Finset.univ.image fun i : Fin k => (Sum.inl e.1.1, i)) ∪
    (Finset.univ.image fun i : Fin k => (Sum.inr e.1.2, i))
  have hhall : ∀ S : Finset ι, S.card ≤ (S.biUnion slots).card := by
    intro S
    let S_pairs : Finset (X × X) := S.image Subtype.val
    let A : Finset X := S_pairs.image Prod.fst
    let B : Finset X := S_pairs.image Prod.snd
    let F : Finset X := A ∪ B
    have hS_eq : S.card = S_pairs.card := (Finset.card_image_of_injective S Subtype.val_injective).symm
    have hS_sub : S_pairs ⊆ (F ×ˢ F).filter (fun p : X × X => E p.1 p.2) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, e.2.2⟩
      · exact Finset.mem_union_left B (Finset.mem_image.mpr ⟨e.1, hp, rfl⟩)
      · exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨e.1, hp, rfl⟩)
    let L_set : Finset ((X ⊕ X) × Fin k) :=
      (A ×ˢ (Finset.univ : Finset (Fin k))).image (fun p => (Sum.inl p.1, p.2))
    let R_set : Finset ((X ⊕ X) × Fin k) :=
      (B ×ˢ (Finset.univ : Finset (Fin k))).image (fun p => (Sum.inr p.1, p.2))
    have hdisj : Disjoint L_set R_set := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      obtain ⟨⟨a, i⟩, _, rfl⟩ := Finset.mem_image.mp hxL
      obtain ⟨⟨b, j⟩, _, hEq⟩ := Finset.mem_image.mp hxR
      simp at hEq
    have hL_sub : L_set ⊆ S.biUnion slots := by
      intro x hx
      obtain ⟨⟨a, i⟩, ha, rfl⟩ := Finset.mem_image.mp hx
      have haA : a ∈ A := (Finset.mem_product.mp ha).1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haA
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hR_sub : R_set ⊆ S.biUnion slots := by
      intro x hx
      obtain ⟨⟨b, j⟩, hb, rfl⟩ := Finset.mem_image.mp hx
      have hbB : b ∈ B := (Finset.mem_product.mp hb).1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hbB
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hinjL : Function.Injective (fun p : X × Fin k => (Sum.inl p.1, p.2) : _ → (X ⊕ X) × Fin k) := by
      rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
      simp at h
      exact Prod.ext h.1 h.2
    have hinjR : Function.Injective (fun p : X × Fin k => (Sum.inr p.1, p.2) : _ → (X ⊕ X) × Fin k) := by
      rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
      simp at h
      exact Prod.ext h.1 h.2
    have hL_card : L_set.card = A.card * k := by
      rw [Finset.card_image_of_injective _ hinjL, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hR_card : R_set.card = B.card * k := by
      rw [Finset.card_image_of_injective _ hinjR, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc S.card
        = S_pairs.card := hS_eq
      _ ≤ ((F ×ˢ F).filter (fun p : X × X => E p.1 p.2)).card := Finset.card_le_card hS_sub
      _ ≤ F.card * k := hcard_bound F
      _ ≤ (A.card + B.card) * k := Nat.mul_le_mul_right k (Finset.card_union_le A B)
      _ = A.card * k + B.card * k := Nat.add_mul _ _ _
      _ = L_set.card + R_set.card := by rw [hL_card, hR_card]
      _ = (L_set ∪ R_set).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (S.biUnion slots).card := Finset.card_le_card (Finset.union_subset hL_sub hR_sub)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hhall
  let R : X × X → Bool := fun p =>
    if h : p ∈ U ×ˢ U ∧ E p.1 p.2 then
      match (f ⟨p, h⟩).1 with
      | Sum.inl _ => true
      | Sum.inr _ => false
    else false
  refine ⟨R, ?_, ?_⟩
  · intro s hs
    let T := U.filter (fun t => E s t ∧ R (s, t) = true)
    let g : X → Fin k := fun t =>
      if h : (s, t) ∈ U ×ˢ U ∧ E s t then (f ⟨(s, t), h⟩).2 else ⟨0, hk⟩
    have hg_inj : Set.InjOn g (T : Set X) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁' := Finset.mem_filter.mp ht₁
      have ht₂' := Finset.mem_filter.mp ht₂
      have h₁ : (s, t₁) ∈ U ×ˢ U ∧ E s t₁ := ⟨Finset.mem_product.mpr ⟨hs, ht₁'.1⟩, ht₁'.2.1⟩
      have h₂ : (s, t₂) ∈ U ×ˢ U ∧ E s t₂ := ⟨Finset.mem_product.mpr ⟨hs, ht₂'.1⟩, ht₂'.2.1⟩
      have hf₁_slot := hf_mem ⟨(s, t₁), h₁⟩
      have hf₂_slot := hf_mem ⟨(s, t₂), h₂⟩
      have hR₁ : R (s, t₁) = true := ht₁'.2.2
      have hR₂ : R (s, t₂) = true := ht₂'.2.2
      dsimp only [R] at hR₁ hR₂
      rw [dif_pos h₁] at hR₁
      rw [dif_pos h₂] at hR₂
      have hfst₁ : (f ⟨(s, t₁), h₁⟩).1 = Sum.inl s := by
        rcases Finset.mem_union.mp hf₁_slot with hL | hR
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hL
          exact congrArg Prod.fst hi.symm
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
          have : (f ⟨(s, t₁), h₁⟩).1 = Sum.inr t₁ := congrArg Prod.fst hj.symm
          rw [this] at hR₁
          simp at hR₁
      have hfst₂ : (f ⟨(s, t₂), h₂⟩).1 = Sum.inl s := by
        rcases Finset.mem_union.mp hf₂_slot with hL | hR
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hL
          exact congrArg Prod.fst hi.symm
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
          have : (f ⟨(s, t₂), h₂⟩).1 = Sum.inr t₂ := congrArg Prod.fst hj.symm
          rw [this] at hR₂
          simp at hR₂
      have hsnd : (f ⟨(s, t₁), h₁⟩).2 = (f ⟨(s, t₂), h₂⟩).2 := by
        dsimp only [g] at hEq
        rwa [dif_pos h₁, dif_pos h₂] at hEq
      have hfEq : f ⟨(s, t₁), h₁⟩ = f ⟨(s, t₂), h₂⟩ := Prod.ext (hfst₁.trans hfst₂.symm) hsnd
      have hsub := hf_inj hfEq
      exact congrArg (fun e : ι => e.1.2) hsub
    calc T.card
        ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hg_inj
      _ = k := by simp
  · intro t ht
    let S := U.filter (fun s => E s t ∧ R (s, t) = false)
    let g : X → Fin k := fun s =>
      if h : (s, t) ∈ U ×ˢ U ∧ E s t then (f ⟨(s, t), h⟩).2 else ⟨0, hk⟩
    have hg_inj : Set.InjOn g (S : Set X) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hs₁' := Finset.mem_filter.mp hs₁
      have hs₂' := Finset.mem_filter.mp hs₂
      have h₁ : (s₁, t) ∈ U ×ˢ U ∧ E s₁ t := ⟨Finset.mem_product.mpr ⟨hs₁'.1, ht⟩, hs₁'.2.1⟩
      have h₂ : (s₂, t) ∈ U ×ˢ U ∧ E s₂ t := ⟨Finset.mem_product.mpr ⟨hs₂'.1, ht⟩, hs₂'.2.1⟩
      have hf₁_slot := hf_mem ⟨(s₁, t), h₁⟩
      have hf₂_slot := hf_mem ⟨(s₂, t), h₂⟩
      have hR₁ : R (s₁, t) = false := hs₁'.2.2
      have hR₂ : R (s₂, t) = false := hs₂'.2.2
      dsimp only [R] at hR₁ hR₂
      rw [dif_pos h₁] at hR₁
      rw [dif_pos h₂] at hR₂
      have hfst₁ : (f ⟨(s₁, t), h₁⟩).1 = Sum.inr t := by
        rcases Finset.mem_union.mp hf₁_slot with hL | hR
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hL
          have : (f ⟨(s₁, t), h₁⟩).1 = Sum.inl s₁ := congrArg Prod.fst hi.symm
          rw [this] at hR₁
          simp at hR₁
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
          exact congrArg Prod.fst hj.symm
      have hfst₂ : (f ⟨(s₂, t), h₂⟩).1 = Sum.inr t := by
        rcases Finset.mem_union.mp hf₂_slot with hL | hR
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hL
          have : (f ⟨(s₂, t), h₂⟩).1 = Sum.inl s₂ := congrArg Prod.fst hi.symm
          rw [this] at hR₂
          simp at hR₂
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
          exact congrArg Prod.fst hj.symm
      have hsnd : (f ⟨(s₁, t), h₁⟩).2 = (f ⟨(s₂, t), h₂⟩).2 := by
        dsimp only [g] at hEq
        rwa [dif_pos h₁, dif_pos h₂] at hEq
      have hfEq : f ⟨(s₁, t), h₁⟩ = f ⟨(s₂, t), h₂⟩ := Prod.ext (hfst₁.trans hfst₂.symm) hsnd
      have hsub := hf_inj hfEq
      exact congrArg (fun e : ι => e.1.1) hsub
    calc S.card
        ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hg_inj
      _ = k := by simp

end OMA.P_mo_61091_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_61091_R1_H2_R1.H2 := by
  intro X E L hL hbound
  classical
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hL.ne
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hk
  have hcard_bound : ∀ F : Finset X,
      ((F ×ˢ F).filter (fun p : X × X => E p.1 p.2)).card ≤ F.card * k := by
    intro F
    have h1 : (∑ s ∈ F, ∑ t ∈ F, if E s t then (1 : ENNReal) else 0) ≤
        (F.card : ENNReal) * (k : ENNReal) := by
      calc (∑ s ∈ F, ∑ t ∈ F, if E s t then (1 : ENNReal) else 0)
          ≤ (F.card : ENNReal) * L := by convert hbound F
        _ ≤ (F.card : ENNReal) * (k : ENNReal) := mul_le_mul' le_rfl hk.le
    rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_one, ← Nat.cast_mul, Nat.cast_le] at h1
    convert h1
  let C : Finset X → Set (X × X → Bool) := fun U =>
    { R | (∀ s ∈ U, (U.filter (fun t => E s t ∧ R (s, t) = true)).card ≤ k) ∧
          (∀ t ∈ U, (U.filter (fun s => E s t ∧ R (s, t) = false)).card ≤ k) }
  have hdir : Directed (· ⊇ ·) C := by
    intro U₁ U₂
    refine ⟨U₁ ∪ U₂, ?_, ?_⟩
    · rintro R ⟨hL₁, hR₁⟩
      refine ⟨fun s hs => ?_, fun t ht => ?_⟩
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans
          (hL₁ s (Finset.mem_union_left U₂ hs))
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans
          (hR₁ t (Finset.mem_union_left U₂ ht))
    · rintro R ⟨hL₂, hR₂⟩
      refine ⟨fun s hs => ?_, fun t ht => ?_⟩
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans
          (hL₂ s (Finset.mem_union_right U₁ hs))
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans
          (hR₂ t (Finset.mem_union_right U₁ ht))
  have hne : ∀ U : Finset X, (C U).Nonempty :=
    OMA.P_mo_61091_R1_H2_R1_H2.exists_finite_allocation E k hk_pos hcard_bound
  have hclosed : ∀ U : Finset X, IsClosed (C U) := by
    intro U
    let π : (X × X → Bool) → (↥(U ×ˢ U) → Bool) := fun R p => R p.1
    have hπ : Continuous π := continuous_pi fun p => continuous_apply p.1
    let D : Set (↥(U ×ˢ U) → Bool) :=
      { r | (∀ s ∈ U, (U.filter (fun t => ∃ ht : (s, t) ∈ U ×ˢ U, E s t ∧ r ⟨(s, t), ht⟩ = true)).card ≤ k) ∧
            (∀ t ∈ U, (U.filter (fun s => ∃ hs : (s, t) ∈ U ×ˢ U, E s t ∧ r ⟨(s, t), hs⟩ = false)).card ≤ k) }
    have hEq : C U = π ⁻¹' D := by
      ext R
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, D, π]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun s hs => ?_, fun t ht => ?_⟩
        · convert h1 s hs using 2
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htU, hst, hE, hr⟩
            exact ⟨htU, hE, hr⟩
          · rintro ⟨htU, hE, hr⟩
            exact ⟨htU, Finset.mem_product.mpr ⟨hs, htU⟩, hE, hr⟩
        · convert h2 t ht using 2
          ext s
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hsU, hst, hE, hr⟩
            exact ⟨hsU, hE, hr⟩
          · rintro ⟨hsU, hE, hr⟩
            exact ⟨hsU, Finset.mem_product.mpr ⟨hsU, ht⟩, hE, hr⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun s hs => ?_, fun t ht => ?_⟩
        · convert h1 s hs using 2
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htU, hE, hr⟩
            exact ⟨htU, Finset.mem_product.mpr ⟨hs, htU⟩, hE, hr⟩
          · rintro ⟨htU, hst, hE, hr⟩
            exact ⟨htU, hE, hr⟩
        · convert h2 t ht using 2
          ext s
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hsU, hE, hr⟩
            exact ⟨hsU, Finset.mem_product.mpr ⟨hsU, ht⟩, hE, hr⟩
          · rintro ⟨hsU, hst, hE, hr⟩
            exact ⟨hsU, hE, hr⟩
    rw [hEq]
    exact (Set.toFinite D).isClosed.preimage hπ
  have hcomp : ∀ U : Finset X, IsCompact (C U) := fun U =>
    isCompact_univ.of_isClosed_subset (hclosed U) (Set.subset_univ _)
  obtain ⟨R, hR⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir hne hcomp hclosed
  refine ⟨fun s t => R (s, t) = true, (k : ENNReal), ENNReal.natCast_lt_top k, ?_, ?_⟩
  · intro s B
    have hmem : R ∈ C (insert s B) := Set.mem_iInter.mp hR (insert s B)
    have hle := hmem.1 s (Finset.mem_insert_self s B)
    have hsub : B.filter (fun t => E s t ∧ R (s, t) = true) ⊆
        (insert s B).filter (fun t => E s t ∧ R (s, t) = true) :=
      Finset.filter_subset_filter _ (Finset.subset_insert s B)
    have hsum : (∑ t ∈ B, if E s t ∧ R (s, t) = true then (1 : ENNReal) else 0) ≤ (k : ENNReal) := by
      simp only [Finset.sum_boole]
      rw [Nat.cast_le]
      exact (Finset.card_le_card hsub).trans hle
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) hsum
    split_ifs <;> simp_all
  · intro t A
    have hmem : R ∈ C (insert t A) := Set.mem_iInter.mp hR (insert t A)
    have hle := hmem.2 t (Finset.mem_insert_self t A)
    have hsub : A.filter (fun s => E s t ∧ ¬ R (s, t) = true) ⊆
        (insert t A).filter (fun s => E s t ∧ R (s, t) = false) := by
      intro s hs
      obtain ⟨hsA, hE, hnot⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hsA, hE, Bool.eq_false_iff.mpr hnot⟩
    have hsum : (∑ s ∈ A, if E s t ∧ ¬ R (s, t) = true then (1 : ENNReal) else 0) ≤ (k : ENNReal) := by
      simp only [Finset.sum_boole]
      rw [Nat.cast_le]
      exact (Finset.card_le_card hsub).trans hle
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) hsum
    split_ifs <;> simp_all
