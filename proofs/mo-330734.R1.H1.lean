import OMAReductions.R_mo_330734_R1
import Mathlib

/-!
# Linear induced-edge families on `2m - 1` vertices are 2-colorable

We prove `OMA.R_mo_330734_R1.H1` using:
1. A purely finite Cherkashin-Kozik / Pluhar greedy permutation coloring bound:
   any linear family `F` of sets of size at least `m ≥ 2` with fewer than
   `(2m - 1) * Nat.choose (2m - 2) (m - 1)` intersecting ordered pairs is 2-colorable.
2. For `m ≥ 7`, the universal degree bound `d(e) ≤ 2m - 2` on at most `(2m - 1)(m - 1)` edges
   immediately yields fewer than `(2m - 1) * Nat.choose (2m - 2) (m - 1)` intersecting pairs.
3. For `m = 2`, no such family exists.
4. For `m = 3`, sparse graphs (`N ≤ 6`) fall to Cherkashin-Kozik, while dense graphs (`N ≥ 7`)
   are covered by two explicit `C_5` edge 2-colorings of `K_5`.
5. For `m ∈ {4, 5, 6}`, sparse graphs fall to Cherkashin-Kozik, while dense graphs have at most
   one family member with few good triples (triples of vertices spanning at least 2 edges),
   bounding `F.card` strictly below the Cherkashin-Kozik threshold.
-/

namespace OMA.MO330734R1H1

open Finset SimpleGraph OMA.S_mo_330734

/-! ### Part 1: Finite Cherkashin-Kozik greedy permutation coloring -/

private def blueSet {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) : ℕ → Finset α
  | 0 => ∅
  | t + 1 =>
      let B := blueSet σ F t
      if ht : t < n then
        let x := σ.symm ⟨t, ht⟩
        if ∃ A ∈ F, x ∈ A ∧ (∀ y ∈ A, (σ y).val ≤ t) ∧ (∀ y ∈ A, y ≠ x → y ∉ B) then
          insert x B
        else B
      else B

private lemma mem_blueSet_lt {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) :
    ∀ t y, y ∈ blueSet σ F t → (σ y).val < t
  | 0, _, hy => (Finset.notMem_empty _ hy).elim
  | t + 1, y, hy => by
      dsimp only [blueSet] at hy
      split_ifs at hy with ht hcond
      · rcases Finset.mem_insert.mp hy with hy_eq | hy'
        · rw [hy_eq]
          simp
        · exact Nat.lt_succ_of_lt (mem_blueSet_lt σ F t y hy')
      · exact Nat.lt_succ_of_lt (mem_blueSet_lt σ F t y hy)
      · exact Nat.lt_succ_of_lt (mem_blueSet_lt σ F t y hy)

private lemma blueSet_subset_succ {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) (t : ℕ) :
    blueSet σ F t ⊆ blueSet σ F (t + 1) := by
  intro y hy
  dsimp only [blueSet]
  split_ifs
  · exact Finset.mem_insert_of_mem hy
  · exact hy
  · exact hy

private lemma blueSet_mono {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    blueSet σ F t₁ ⊆ blueSet σ F t₂ := by
  induction t₂ with
  | zero =>
      have ht1 : t₁ = 0 := by omega
      subst ht1
      exact Subset.rfl
  | succ t₂ ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Subset.rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (blueSet_subset_succ σ F t₂)

private lemma mem_blueSet_iff_of_lt {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) {y : α} :
    ∀ t, (σ y).val < t → (y ∈ blueSet σ F t ↔ y ∈ blueSet σ F ((σ y).val + 1))
  | 0, h => by omega
  | t + 1, h => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with heq | hlt
      · rw [heq]
      · rw [← mem_blueSet_iff_of_lt σ F t hlt]
        dsimp only [blueSet]
        split_ifs with ht hcond
        · constructor
          · intro hy
            rcases Finset.mem_insert.mp hy with hy_eq | hy'
            · rw [hy_eq] at hlt
              simp at hlt
            · exact hy'
          · exact Finset.mem_insert_of_mem
        · rfl
        · rfl

private lemma mem_blueSet_final_iff {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (F : Finset (Finset α)) (x : α) :
    x ∈ blueSet σ F n ↔
      ∃ A ∈ F, x ∈ A ∧ (∀ y ∈ A, (σ y).val ≤ (σ x).val) ∧
        (∀ y ∈ A, y ≠ x → y ∉ blueSet σ F n) := by
  have hxlt : (σ x).val < n := (σ x).isLt
  rw [mem_blueSet_iff_of_lt σ F n hxlt]
  dsimp only [blueSet]
  rw [dif_pos hxlt]
  have hsymm : σ.symm ⟨(σ x).val, hxlt⟩ = x := by
    have hfin : (⟨(σ x).val, hxlt⟩ : Fin n) = σ x := Fin.ext rfl
    rw [hfin, σ.symm_apply_apply]
  rw [hsymm]
  have hxnot : x ∉ blueSet σ F (σ x).val := fun h =>
    Nat.lt_irrefl _ (mem_blueSet_lt σ F (σ x).val x h)
  have hiff_cond :
      (∃ A ∈ F, x ∈ A ∧ (∀ y ∈ A, (σ y).val ≤ (σ x).val) ∧
          (∀ y ∈ A, y ≠ x → y ∉ blueSet σ F (σ x).val)) ↔
      (∃ A ∈ F, x ∈ A ∧ (∀ y ∈ A, (σ y).val ≤ (σ x).val) ∧
          (∀ y ∈ A, y ≠ x → y ∉ blueSet σ F n)) := by
    constructor
    · rintro ⟨A, hAF, hxA, hmax, hred⟩
      refine ⟨A, hAF, hxA, hmax, fun y hyA hyx hyB => ?_⟩
      have hylt : (σ y).val < (σ x).val := by
        have hle := hmax y hyA
        have hne : (σ y).val ≠ (σ x).val := fun he => hyx (σ.injective (Fin.ext he))
        omega
      have hy1 : y ∈ blueSet σ F ((σ y).val + 1) :=
        (mem_blueSet_iff_of_lt σ F n (lt_trans hylt hxlt)).mp hyB
      exact hred y hyA hyx (blueSet_mono σ F (Nat.succ_le_of_lt hylt) hy1)
    · rintro ⟨A, hAF, hxA, hmax, hred⟩
      exact ⟨A, hAF, hxA, hmax, fun y hyA hyx hyB =>
        hred y hyA hyx (blueSet_mono σ F (le_of_lt hxlt) hyB)⟩
  split_ifs with hcond
  · exact iff_of_true (Finset.mem_insert_self x _) (hiff_cond.mp hcond)
  · exact iff_of_false hxnot (mt hiff_cond.mpr hcond)

private abbrev BadPair {α : Type*} {n : ℕ} (σ : α ≃ Fin n) (A B : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, (σ a).val ≤ (σ b).val

private lemma exists_badPair_of_not_mixed {α : Type*} [DecidableEq α] {n m : ℕ}
    (hm : 2 ≤ m) (σ : α ≃ Fin n) (F : Finset (Finset α))
    (hsize : ∀ E ∈ F, m ≤ E.card)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1)
    (hfail : ¬ ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E,
      decide (x ∈ blueSet σ F n) ≠ decide (y ∈ blueSet σ F n)) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A ∩ B).card = 1 ∧ BadPair σ A B := by
  classical
  push Not at hfail
  obtain ⟨B, hBF, hmono⟩ := hfail
  have hBne : B.Nonempty := Finset.card_pos.mp (by have := hsize B hBF; omega)
  have hBall_blue : ∀ y ∈ B, y ∈ blueSet σ F n := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y₀, hy₀B, hy₀not⟩ := hnot
    have hBall_red : ∀ y ∈ B, y ∉ blueSet σ F n := by
      intro y hyB hyin
      have heq := hmono y hyB y₀ hy₀B
      simp [hyin, hy₀not] at heq
    obtain ⟨x, hxB, hxmax⟩ := Finset.exists_max_image B (fun z => (σ z).val) hBne
    have hxin : x ∈ blueSet σ F n :=
      (mem_blueSet_final_iff σ F x).mpr ⟨B, hBF, hxB, fun y hy => hxmax y hy,
        fun y hy _ => hBall_red y hy⟩
    exact hBall_red x hxB hxin
  obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B (fun z => (σ z).val) hBne
  obtain ⟨A, hAF, hbA, hamax, hared⟩ := (mem_blueSet_final_iff σ F b).mp (hBall_blue b hbB)
  have hAne : 1 < A.card := by have := hsize A hAF; omega
  obtain ⟨a₀, ha₀A, ha₀ne⟩ := Finset.exists_mem_ne hAne b
  have hAB : A ≠ B := by
    intro heq
    subst heq
    exact hared a₀ ha₀A ha₀ne (hBall_blue a₀ ha₀A)
  have hinter_card : (A ∩ B).card = 1 := by
    have hle := hlin A hAF B hBF hAB
    have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hbA, hbB⟩⟩
    omega
  refine ⟨A, hAF, B, hBF, hAB, hinter_card, fun a haA y hyB => ?_⟩
  exact (hamax a haA).trans (hbmin y hyB)

private def extendPerm {α : Type*} [DecidableEq α] {U : Finset α}
    (π : Equiv.Perm U) : Equiv.Perm α where
  toFun x := if hx : x ∈ U then (π ⟨x, hx⟩).val else x
  invFun x := if hx : x ∈ U then (π.symm ⟨x, hx⟩).val else x
  left_inv x := by
    by_cases hx : x ∈ U
    · simp [hx, (π ⟨x, hx⟩).property]
    · simp [hx]
  right_inv x := by
    by_cases hx : x ∈ U
    · simp [hx, (π.symm ⟨x, hx⟩).property]
    · simp [hx]

private lemma extendPerm_apply_mem {α : Type*} [DecidableEq α] {U : Finset α}
    (π : Equiv.Perm U) (x : U) : extendPerm π x.val = (π x).val := by
  change (if hx : x.val ∈ U then (π ⟨x.val, hx⟩).val else x.val) = (π x).val
  rw [dif_pos x.property]

private lemma card_perm_bad_fixed {α : Type*} [DecidableEq α] {n : ℕ}
    (σ : α ≃ Fin n) (A B : Finset α) (hinter : (A ∩ B).card = 1) :
    ((Finset.univ : Finset (Equiv.Perm ↥(A ∪ B))).filter
      (fun π => BadPair ((extendPerm π).trans σ) A B)).card =
      (A.card - 1).factorial * (B.card - 1).factorial := by
  classical
  let U : Finset α := A ∪ B
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hinter
  have hx₀A : x₀ ∈ A := (Finset.mem_inter.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)).1
  have hx₀B : x₀ ∈ B := (Finset.mem_inter.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)).2
  have hx₀U : x₀ ∈ U := Finset.mem_union_left B hx₀A
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x₀, hx₀A⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x₀, hx₀B⟩
  have hUcard : U.card = (A.card - 1) + 1 + (B.card - 1) := by
    have h := Finset.card_union_add_card_inter A B
    rw [hinter] at h
    dsimp only [U]
    omega
  let img : Finset (Fin n) := U.image σ
  have himg_card : img.card = U.card := Finset.card_image_of_injective U σ.injective
  let eImg : Fin U.card ≃o img := img.orderIsoOfFin himg_card
  let rank : ↥U ≃ Fin U.card :=
    { toFun := fun x => eImg.symm ⟨σ x.val, Finset.mem_image_of_mem σ x.property⟩
      invFun := fun i =>
        let y := (eImg i).val
        have hy : y ∈ U.image σ := (eImg i).property
        ⟨σ.symm y, by
          obtain ⟨z, hzU, hzy⟩ := Finset.mem_image.mp hy
          simpa [← hzy] using hzU⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        rw [eImg.apply_symm_apply]
        exact σ.symm_apply_apply x.val
      right_inv := fun i => by
        apply eImg.injective
        dsimp only
        rw [eImg.apply_symm_apply]
        apply Subtype.ext
        exact σ.apply_symm_apply (eImg i).val }
  have hrank_le (x y : ↥U) : (σ x.val).val ≤ (σ y.val).val ↔ (rank x).val ≤ (rank y).val := by
    have h1 : (σ x.val).val ≤ (σ y.val).val ↔
        (⟨σ x.val, Finset.mem_image_of_mem σ x.property⟩ : ↥img) ≤
        ⟨σ y.val, Finset.mem_image_of_mem σ y.property⟩ := Iff.rfl
    rw [h1, ← eImg.symm.le_iff_le]
    rfl
  let mid : Fin U.card := ⟨A.card - 1, by omega⟩
  let A' : Finset α := A.erase x₀
  let B' : Finset α := B.erase x₀
  have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hx₀A
  have hB'_card : B'.card = B.card - 1 := Finset.card_erase_of_mem hx₀B
  have hAB'_disj : ∀ z, z ∈ A' → z ∈ B' → False := by
    intro z hzA hzB
    have hmem : z ∈ A ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzA, Finset.mem_of_mem_erase hzB⟩
    rw [hx₀_eq, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hzA).1 hmem
  let GoodPhi (φ : ↥U ≃ Fin U.card) : Prop :=
    ∀ (a b : ↥U), a.val ∈ A → b.val ∈ B → (φ a).val ≤ (φ b).val
  have hbad_iff (π : Equiv.Perm ↥U) :
      BadPair ((extendPerm π).trans σ) A B ↔ GoodPhi (π.trans rank) := by
    constructor
    · intro h a b ha hb
      have h1 := h a.val ha b.val hb
      change (σ (extendPerm π a.val)).val ≤ (σ (extendPerm π b.val)).val at h1
      rw [extendPerm_apply_mem π a, extendPerm_apply_mem π b] at h1
      exact (hrank_le (π a) (π b)).mp h1
    · intro h a ha b hb
      have haU : a ∈ U := Finset.mem_union_left B ha
      have hbU : b ∈ U := Finset.mem_union_right A hb
      have h1 := h ⟨a, haU⟩ ⟨b, hbU⟩ ha hb
      change (σ (extendPerm π a)).val ≤ (σ (extendPerm π b)).val
      rw [extendPerm_apply_mem π ⟨a, haU⟩, extendPerm_apply_mem π ⟨b, hbU⟩]
      exact (hrank_le (π ⟨a, haU⟩) (π ⟨b, hbU⟩)).mpr h1
  let step1 : Equiv.Perm ↥U ≃ (↥U ≃ Fin U.card) :=
    { toFun := fun π => π.trans rank
      invFun := fun φ => φ.trans rank.symm
      left_inv := fun π => by ext x; simp
      right_inv := fun φ => by ext x; simp }
  have hcard1 :
      ((Finset.univ : Finset (Equiv.Perm ↥U)).filter
        (fun π => BadPair ((extendPerm π).trans σ) A B)).card =
      ((Finset.univ : Finset (↥U ≃ Fin U.card)).filter GoodPhi).card := by
    apply Finset.card_nbij step1
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, (hbad_iff π).mp hπ.2⟩
    · intro π₁ _ π₂ _ heq
      exact step1.injective heq
    · intro φ hφ
      simp only [Finset.mem_coe, Finset.mem_filter] at hφ
      refine ⟨step1.symm φ, ?_, step1.apply_symm_apply φ⟩
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hbad_iff]
      have hs : (step1.symm φ).trans rank = φ := step1.apply_symm_apply φ
      rw [hs]
      exact hφ.2
  refine (?_ : _ = ((Finset.univ : Finset (↥U ≃ Fin U.card)).filter GoodPhi).card).trans ?_
  · convert hcard1
  have hgood_char (φ : ↥U ≃ Fin U.card) :
      GoodPhi φ ↔
        φ ⟨x₀, hx₀U⟩ = mid ∧
        (∀ x : ↥U, x.val ∈ A' → (φ x).val < A.card - 1) ∧
        (∀ y : ↥U, y.val ∈ B' → A.card - 1 < (φ y).val) := by
    constructor
    · intro hφ
      let k := (φ ⟨x₀, hx₀U⟩).val
      have hAlt : ∀ x : ↥U, x.val ∈ A' → (φ x).val < k := by
        intro x hx
        have hle := hφ x ⟨x₀, hx₀U⟩ (Finset.mem_of_mem_erase hx) hx₀B
        have hne : φ x ≠ φ ⟨x₀, hx₀U⟩ := fun he =>
          (Finset.mem_erase.mp hx).1 (congrArg Subtype.val (φ.injective he))
        have hval_ne : (φ x).val ≠ k := fun he => hne (Fin.ext he)
        omega
      have hBgt : ∀ y : ↥U, y.val ∈ B' → k < (φ y).val := by
        intro y hy
        have hle := hφ ⟨x₀, hx₀U⟩ y hx₀A (Finset.mem_of_mem_erase hy)
        have hne : φ ⟨x₀, hx₀U⟩ ≠ φ y := fun he =>
          (Finset.mem_erase.mp hy).1 (congrArg Subtype.val (φ.injective he)).symm
        have hval_ne : k ≠ (φ y).val := fun he => hne (Fin.ext he)
        omega
      have hk_ge : A.card - 1 ≤ k := by
        let fA : ↥A' → Fin k := fun x =>
          ⟨(φ ⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩).val,
            hAlt ⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩ x.property⟩
        have hfA : Function.Injective fA := by
          intro x y hxy
          have hveq : (fA x).val = (fA y).val := congrArg Fin.val hxy
          dsimp only [fA] at hveq
          have hUeq : (⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩ : ↥U) =
              ⟨y.val, Finset.mem_union_left B (Finset.mem_of_mem_erase y.property)⟩ :=
            φ.injective (Fin.ext hveq)
          exact Subtype.ext (congrArg (Subtype.val : ↥U → α) hUeq)
        have hc := Fintype.card_le_of_injective fA hfA
        rw [Fintype.card_coe, hA'_card, Fintype.card_fin] at hc
        exact hc
      have hk_le : k ≤ A.card - 1 := by
        let fB : ↥B' → Fin (U.card - 1 - k) := fun y =>
          have hyU : y.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y.property)
          have hgt := hBgt ⟨y.val, hyU⟩ y.property
          have hlt := (φ ⟨y.val, hyU⟩).isLt
          ⟨(φ ⟨y.val, hyU⟩).val - (k + 1), by omega⟩
        have hfB : Function.Injective fB := by
          intro y₁ y₂ hy
          have hy1U : y₁.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y₁.property)
          have hy2U : y₂.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y₂.property)
          have hgt1 := hBgt ⟨y₁.val, hy1U⟩ y₁.property
          have hgt2 := hBgt ⟨y₂.val, hy2U⟩ y₂.property
          have hveq : (fB y₁).val = (fB y₂).val := congrArg Fin.val hy
          dsimp only [fB] at hveq
          have hveq' : (φ ⟨y₁.val, hy1U⟩).val = (φ ⟨y₂.val, hy2U⟩).val := by omega
          have hUeq : (⟨y₁.val, hy1U⟩ : ↥U) = ⟨y₂.val, hy2U⟩ := φ.injective (Fin.ext hveq')
          exact Subtype.ext (congrArg (Subtype.val : ↥U → α) hUeq)
        have hc := Fintype.card_le_of_injective fB hfB
        rw [Fintype.card_coe, hB'_card, Fintype.card_fin] at hc
        omega
      have hk_eq : k = A.card - 1 := le_antisymm hk_le hk_ge
      refine ⟨Fin.ext hk_eq, fun x hx => hk_eq ▸ hAlt x hx, fun y hy => hk_eq ▸ hBgt y hy⟩
    · rintro ⟨hmid, hlt, hgt⟩ a b ha hb
      by_cases hax : a.val = x₀
      · have hae : a = ⟨x₀, hx₀U⟩ := Subtype.ext hax
        rw [hae, hmid]
        by_cases hbx : b.val = x₀
        · have hbe : b = ⟨x₀, hx₀U⟩ := Subtype.ext hbx
          rw [hbe, hmid]
        · exact le_of_lt (hgt b (Finset.mem_erase.mpr ⟨hbx, hb⟩))
      · have hal : (φ a).val < A.card - 1 := hlt a (Finset.mem_erase.mpr ⟨hax, ha⟩)
        by_cases hbx : b.val = x₀
        · have hbe : b = ⟨x₀, hx₀U⟩ := Subtype.ext hbx
          rw [hbe, hmid]
          exact le_of_lt hal
        · have hbg : A.card - 1 < (φ b).val := hgt b (Finset.mem_erase.mpr ⟨hbx, hb⟩)
          omega
  let toPair : {φ : ↥U ≃ Fin U.card // GoodPhi φ} → (↥A' ≃ Fin (A.card - 1)) × (↥B' ≃ Fin (B.card - 1)) :=
    fun ⟨φ, hφ⟩ =>
      have hc := (hgood_char φ).mp hφ
      let fA : ↥A' → Fin (A.card - 1) := fun x =>
        ⟨(φ ⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩).val,
          hc.2.1 ⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩ x.property⟩
      have hfA : Function.Injective fA := fun x y hxy => by
        have hveq : (fA x).val = (fA y).val := congrArg Fin.val hxy
        dsimp only [fA] at hveq
        have hUeq : (⟨x.val, Finset.mem_union_left B (Finset.mem_of_mem_erase x.property)⟩ : ↥U) =
            ⟨y.val, Finset.mem_union_left B (Finset.mem_of_mem_erase y.property)⟩ :=
          φ.injective (Fin.ext hveq)
        exact Subtype.ext (congrArg (Subtype.val : ↥U → α) hUeq)
      let fB : ↥B' → Fin (B.card - 1) := fun y =>
        have hyU : y.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y.property)
        have hgt := hc.2.2 ⟨y.val, hyU⟩ y.property
        have hlt := (φ ⟨y.val, hyU⟩).isLt
        ⟨(φ ⟨y.val, hyU⟩).val - A.card, by omega⟩
      have hfB : Function.Injective fB := fun y₁ y₂ hy => by
        have hy1U : y₁.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y₁.property)
        have hy2U : y₂.val ∈ U := Finset.mem_union_right A (Finset.mem_of_mem_erase y₂.property)
        have hgt1 := hc.2.2 ⟨y₁.val, hy1U⟩ y₁.property
        have hgt2 := hc.2.2 ⟨y₂.val, hy2U⟩ y₂.property
        have hveq : (fB y₁).val = (fB y₂).val := congrArg Fin.val hy
        dsimp only [fB] at hveq
        have hveq' : (φ ⟨y₁.val, hy1U⟩).val = (φ ⟨y₂.val, hy2U⟩).val := by omega
        have hUeq : (⟨y₁.val, hy1U⟩ : ↥U) = ⟨y₂.val, hy2U⟩ := φ.injective (Fin.ext hveq')
        exact Subtype.ext (congrArg (Subtype.val : ↥U → α) hUeq)
      (Equiv.ofBijective fA ((Fintype.bijective_iff_injective_and_card fA).mpr
        ⟨hfA, by rw [Fintype.card_coe, hA'_card, Fintype.card_fin]⟩),
       Equiv.ofBijective fB ((Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨hfB, by rw [Fintype.card_coe, hB'_card, Fintype.card_fin]⟩))
  let ofPair : (↥A' ≃ Fin (A.card - 1)) × (↥B' ≃ Fin (B.card - 1)) → {φ : ↥U ≃ Fin U.card // GoodPhi φ} :=
    fun ⟨eA, eB⟩ =>
      let f : ↥U → Fin U.card := fun z =>
        if hA : z.val ∈ A' then ⟨(eA ⟨z.val, hA⟩).val, by have := (eA ⟨z.val, hA⟩).isLt; omega⟩
        else if hB : z.val ∈ B' then ⟨A.card + (eB ⟨z.val, hB⟩).val, by have := (eB ⟨z.val, hB⟩).isLt; omega⟩
        else mid
      have hmid_mem : ∀ z : ↥U, z.val ∉ A' → z.val ∉ B' → z.val = x₀ := by
        intro z hA hB
        rcases Finset.mem_union.mp z.property with hzA | hzB
        · by_contra hne
          exact hA (Finset.mem_erase.mpr ⟨hne, hzA⟩)
        · by_contra hne
          exact hB (Finset.mem_erase.mpr ⟨hne, hzB⟩)
      have hf : Function.Injective f := by
        intro z₁ z₂ hz
        have hveq : (f z₁).val = (f z₂).val := congrArg Fin.val hz
        by_cases hA1 : z₁.val ∈ A' <;> by_cases hA2 : z₂.val ∈ A'
        · simp only [f, dif_pos hA1, dif_pos hA2] at hveq
          have hAeq : (⟨z₁.val, hA1⟩ : ↥A') = ⟨z₂.val, hA2⟩ := eA.injective (Fin.ext hveq)
          exact Subtype.ext (congrArg (Subtype.val : ↥A' → α) hAeq)
        · by_cases hB2 : z₂.val ∈ B'
          · simp only [f, dif_pos hA1, dif_neg hA2, dif_pos hB2] at hveq
            have := (eA ⟨z₁.val, hA1⟩).isLt
            omega
          · simp only [f, dif_pos hA1, dif_neg hA2, dif_neg hB2, mid] at hveq
            have := (eA ⟨z₁.val, hA1⟩).isLt
            omega
        · by_cases hB1 : z₁.val ∈ B'
          · simp only [f, dif_neg hA1, dif_pos hB1, dif_pos hA2] at hveq
            have := (eA ⟨z₂.val, hA2⟩).isLt
            omega
          · simp only [f, dif_neg hA1, dif_neg hB1, dif_pos hA2, mid] at hveq
            have := (eA ⟨z₂.val, hA2⟩).isLt
            omega
        · by_cases hB1 : z₁.val ∈ B' <;> by_cases hB2 : z₂.val ∈ B'
          · simp only [f, dif_neg hA1, dif_pos hB1, dif_neg hA2, dif_pos hB2] at hveq
            have hbe : (eB ⟨z₁.val, hB1⟩).val = (eB ⟨z₂.val, hB2⟩).val := by omega
            have hBeq : (⟨z₁.val, hB1⟩ : ↥B') = ⟨z₂.val, hB2⟩ := eB.injective (Fin.ext hbe)
            exact Subtype.ext (congrArg (Subtype.val : ↥B' → α) hBeq)
          · simp only [f, dif_neg hA1, dif_pos hB1, dif_neg hA2, dif_neg hB2, mid] at hveq
            omega
          · simp only [f, dif_neg hA1, dif_neg hB1, dif_neg hA2, dif_pos hB2, mid] at hveq
            omega
          · exact Subtype.ext ((hmid_mem z₁ hA1 hB1).trans (hmid_mem z₂ hA2 hB2).symm)
      let φ : ↥U ≃ Fin U.card := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Fintype.card_coe, Fintype.card_fin]⟩)
      have hφ : GoodPhi φ := (hgood_char φ).mpr ⟨by
        change f ⟨x₀, hx₀U⟩ = mid
        simp [f, A', B'], fun x hx => by
          change (f x).val < A.card - 1
          simp only [f, dif_pos hx]
          exact (eA ⟨x.val, hx⟩).isLt, fun y hy => by
          change A.card - 1 < (f y).val
          have hny : y.val ∉ A' := fun hA => hAB'_disj y.val hA hy
          simp only [f, dif_neg hny, dif_pos hy]
          omega⟩
      ⟨φ, hφ⟩
  have hbij : Function.Bijective toPair := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofPair, ?_, ?_⟩
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      apply Equiv.ext
      intro z
      apply Fin.ext
      have hc := (hgood_char φ).mp hφ
      dsimp only [toPair, ofPair]
      simp only [Equiv.ofBijective_apply]
      by_cases hA : z.val ∈ A'
      · rw [dif_pos hA]
      · by_cases hB : z.val ∈ B'
        · rw [dif_neg hA, dif_pos hB]
          have hgt := hc.2.2 z hB
          dsimp only
          have hze : (⟨z.val, Finset.mem_union_right A (Finset.mem_of_mem_erase hB)⟩ : ↥U) = z :=
            Subtype.ext rfl
          rw [hze]
          omega
        · rw [dif_neg hA, dif_neg hB]
          have hzx : z = ⟨x₀, hx₀U⟩ := by
            apply Subtype.ext
            rcases Finset.mem_union.mp z.property with hzA | hzB
            · by_contra hne; exact hA (Finset.mem_erase.mpr ⟨hne, hzA⟩)
            · by_contra hne; exact hB (Finset.mem_erase.mpr ⟨hne, hzB⟩)
          rw [hzx, hc.1]
    · rintro ⟨eA, eB⟩
      apply Prod.ext
      · apply Equiv.ext
        intro x
        apply Fin.ext
        dsimp only [toPair, ofPair]
        simp only [Equiv.ofBijective_apply, dif_pos x.property]
      · apply Equiv.ext
        intro y
        apply Fin.ext
        have hny : y.val ∉ A' := fun hA => hAB'_disj y.val hA y.property
        dsimp only [toPair, ofPair]
        simp only [Equiv.ofBijective_apply, dif_neg hny, dif_pos y.property, Subtype.coe_eta]
        omega
  have hcard2 : ((Finset.univ : Finset (↥U ≃ Fin U.card)).filter GoodPhi).card =
      Fintype.card ((↥A' ≃ Fin (A.card - 1)) × (↥B' ≃ Fin (B.card - 1))) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_of_bijective hbij
  rw [hcard2, Fintype.card_prod]
  have h1 : Fintype.card (↥A' ≃ Fin (A.card - 1)) = (A.card - 1).factorial := by
    have he1 : ↥A' ≃ Fin (A.card - 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA'_card])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he1.symm), Fintype.card_perm,
      Fintype.card_coe, hA'_card]
  have h2 : Fintype.card (↥B' ≃ Fin (B.card - 1)) = (B.card - 1).factorial := by
    have he2 : ↥B' ≃ Fin (B.card - 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'_card])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he2.symm), Fintype.card_perm,
      Fintype.card_coe, hB'_card]
  rw [h1, h2]

private lemma card_badPair_mul_le {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (A B : Finset α) (hA : m ≤ A.card) (hB : m ≤ B.card)
    (hinter : (A ∩ B).card = 1) :
    ((Finset.univ : Finset (α ≃ Fin (Fintype.card α))).filter (fun σ => BadPair σ A B)).card *
        ((2 * m - 1) * Nat.choose (2 * m - 2) (m - 1)) ≤
      Fintype.card (α ≃ Fin (Fintype.card α)) := by
  classical
  let n := Fintype.card α
  let U : Finset α := A ∪ B
  have hUcard : U.card = A.card + B.card - 1 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hinter] at h
    dsimp only [U]
    omega
  have hdouble :
      ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card * U.card.factorial =
        Fintype.card (α ≃ Fin n) * ((A.card - 1).factorial * (B.card - 1).factorial) := by
    let ind (σ : α ≃ Fin n) (π : Equiv.Perm ↥U) : ℕ :=
      if BadPair ((extendPerm π).trans σ) A B then 1 else 0
    have hL : (∑ π : Equiv.Perm ↥U, ∑ σ : α ≃ Fin n, ind σ π) =
        ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card * U.card.factorial := by
      have hper (π : Equiv.Perm ↥U) :
          (∑ σ : α ≃ Fin n, ind σ π) =
            ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card := by
        let act : (α ≃ Fin n) ≃ (α ≃ Fin n) :=
          { toFun := fun σ => (extendPerm π).trans σ
            invFun := fun σ => (extendPerm π).symm.trans σ
            left_inv := fun σ => by ext x; simp
            right_inv := fun σ => by ext x; simp }
        rw [Finset.card_filter]
        exact Equiv.sum_comp act (fun σ => if BadPair σ A B then 1 else 0)
      simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
        smul_eq_mul, mul_comm]
    have hR : (∑ σ : α ≃ Fin n, ∑ π : Equiv.Perm ↥U, ind σ π) =
        Fintype.card (α ≃ Fin n) * ((A.card - 1).factorial * (B.card - 1).factorial) := by
      have hper (σ : α ≃ Fin n) :
          (∑ π : Equiv.Perm ↥U, ind σ π) = (A.card - 1).factorial * (B.card - 1).factorial := by
        rw [← Finset.card_filter]
        convert card_perm_bad_fixed σ A B hinter
      simp_rw [hper, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hL, Finset.sum_comm, hR]
  have hfac_eq :
      U.card.factorial =
        ((A.card + B.card - 1) * Nat.choose (A.card + B.card - 2) (A.card - 1)) *
          ((A.card - 1).factorial * (B.card - 1).factorial) := by
    have h1 : U.card.factorial = (A.card + B.card - 1) * (A.card + B.card - 2).factorial := by
      rw [hUcard]
      have hsub : A.card + B.card - 1 = (A.card + B.card - 2) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have h2 := Nat.choose_mul_factorial_mul_factorial (show A.card - 1 ≤ A.card + B.card - 2 by omega)
    have hsub2 : A.card + B.card - 2 - (A.card - 1) = B.card - 1 := by omega
    rw [hsub2] at h2
    rw [h1, ← h2]
    ring
  rw [hfac_eq, ← mul_assoc] at hdouble
  have hpos : 0 < (A.card - 1).factorial * (B.card - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hexact :
      ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card *
        ((A.card + B.card - 1) * Nat.choose (A.card + B.card - 2) (A.card - 1)) =
      Fintype.card (α ≃ Fin n) :=
    Nat.eq_of_mul_eq_mul_right hpos hdouble
  have hchoose_le :
      Nat.choose (2 * m - 2) (m - 1) ≤ Nat.choose (A.card + B.card - 2) (A.card - 1) := by
    let k := m - 1
    let a' := A.card - 1
    let b' := B.card - 1
    have hkk : 2 * m - 2 = k + k := by dsimp only [k]; omega
    have hab : A.card + B.card - 2 = a' + b' := by dsimp only [a', b']; omega
    rw [hkk, hab]
    calc
      Nat.choose (k + k) k ≤ Nat.choose (a' + k) k := Nat.choose_le_choose k (by omega)
      _ = Nat.choose (a' + k) a' := by
        rw [← Nat.choose_symm (show k ≤ a' + k by omega)]
        congr 1
        omega
      _ ≤ Nat.choose (a' + b') a' := Nat.choose_le_choose a' (by omega)
  have hden_le :
      (2 * m - 1) * Nat.choose (2 * m - 2) (m - 1) ≤
        (A.card + B.card - 1) * Nat.choose (A.card + B.card - 2) (A.card - 1) :=
    Nat.mul_le_mul (by omega) hchoose_le
  calc
    ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card *
        ((2 * m - 1) * Nat.choose (2 * m - 2) (m - 1))
        ≤ ((Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ A B)).card *
            ((A.card + B.card - 1) * Nat.choose (A.card + B.card - 2) (A.card - 1)) :=
          Nat.mul_le_mul_left _ hden_le
    _ = Fintype.card (α ≃ Fin n) := hexact

private lemma two_colorable_of_pairs_lt {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (F : Finset (Finset α))
    (hsize : ∀ E ∈ F, m ≤ E.card)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1)
    (hpairs : ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)).card <
      (2 * m - 1) * Nat.choose (2 * m - 2) (m - 1)) :
    ∃ c : α → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  let n := Fintype.card α
  let D := (2 * m - 1) * Nat.choose (2 * m - 2) (m - 1)
  have hDpos : 0 < D := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  let P := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)
  let BadAll : Finset (α ≃ Fin n) :=
    Finset.univ.filter (fun σ => ∃ p ∈ P, BadPair σ p.1 p.2)
  have hsub : BadAll ⊆ P.biUnion (fun p =>
      (Finset.univ : Finset (α ≃ Fin n)).filter (fun σ => BadPair σ p.1 p.2)) := by
    intro σ hσ
    obtain ⟨p, hpP, hbad⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  have hbound : BadAll.card * D ≤ P.card * Fintype.card (α ≃ Fin n) := by
    calc
      BadAll.card * D
          ≤ (P.biUnion (fun p => (Finset.univ : Finset (α ≃ Fin n)).filter
              (fun σ => BadPair σ p.1 p.2))).card * D :=
            Nat.mul_le_mul_right D (Finset.card_le_card hsub)
      _ ≤ (∑ p ∈ P, ((Finset.univ : Finset (α ≃ Fin n)).filter
            (fun σ => BadPair σ p.1 p.2)).card) * D :=
            Nat.mul_le_mul_right D Finset.card_biUnion_le
      _ = ∑ p ∈ P, ((Finset.univ : Finset (α ≃ Fin n)).filter
            (fun σ => BadPair σ p.1 p.2)).card * D := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ P, Fintype.card (α ≃ Fin n) := by
            apply Finset.sum_le_sum
            intro p hpP
            have hp := Finset.mem_filter.mp hpP
            have hp1 := (Finset.mem_product.mp hp.1).1
            have hp2 := (Finset.mem_product.mp hp.1).2
            exact card_badPair_mul_le hm p.1 p.2 (hsize p.1 hp1) (hsize p.2 hp2) hp.2.2
      _ = P.card * Fintype.card (α ≃ Fin n) := by simp
  have hcard_pos : 0 < Fintype.card (α ≃ Fin n) := by
    have he : α ≃ Fin n := Fintype.equivFin α
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he.symm), Fintype.card_perm]
    exact Nat.factorial_pos _
  have hlt_mul : BadAll.card * D < D * Fintype.card (α ≃ Fin n) :=
    lt_of_le_of_lt hbound (Nat.mul_lt_mul_of_pos_right hpairs hcard_pos)
  have hlt : BadAll.card < (Finset.univ : Finset (α ≃ Fin n)).card := by
    rw [Finset.card_univ]
    rw [mul_comm D] at hlt_mul
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  obtain ⟨σ, _, hσnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun x => decide (x ∈ blueSet σ F n), ?_⟩
  by_contra hfail
  obtain ⟨A, hAF, B, hBF, hAB, hinter, hbad⟩ :=
    exists_badPair_of_not_mixed hm σ F hsize hlin hfail
  apply hσnot
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A, B),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAF, hBF⟩, hAB, hinter⟩, hbad⟩

/-! ### Part 2: Universal pair-count bounds for linear families -/

private lemma card_offDiag_product {α : Type*} [DecidableEq α] (F : Finset α) :
    ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).card = F.card * (F.card - 1) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := F ×ˢ F) (fun p => p.1 ≠ p.2)
  have heq : ((F ×ˢ F).filter (fun p => ¬ p.1 ≠ p.2)).card = F.card := by
    apply Finset.card_nbij Prod.fst
    · intro p hp
      exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · intro p hp q hq hfst
      have hp' : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' : q.1 = q.2 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      exact Prod.ext hfst (hp'.symm.trans (hfst.trans hq'))
    · intro x hx
      have hx' := Finset.mem_coe.mp hx
      exact ⟨(x, x), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', hx'⟩, by simp⟩), rfl⟩
  rw [heq, Finset.card_product] at hsum
  cases hc : F.card with
  | zero =>
      rw [hc] at hsum
      omega
  | succ k =>
      rw [hc] at hsum
      simp only [Nat.add_sub_cancel]
      nlinarith

private lemma pairs_le_card_mul_pred {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)).card ≤
      F.card * (F.card - 1) := by
  have hsub : (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1) ⊆
      (F ×ˢ F).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1⟩
  exact (Finset.card_le_card hsub).trans (le_of_eq (card_offDiag_product F))

private lemma pairs_le_edge_deg_bound {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (U : Finset α) (F : Finset (Finset α))
    (hsubU : ∀ E ∈ F, E ⊆ U)
    (hsize : ∀ E ∈ F, m ≤ E.card)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)).card ≤
      U.card * ((U.card - 1) / (m - 1)) * (((U.card - 1) / (m - 1)) - 1) := by
  classical
  let P := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)
  let deg (e : α) : ℕ := (F.filter (fun E => e ∈ E)).card
  have hdeg_le (e : α) (he : e ∈ U) : deg e ≤ (U.card - 1) / (m - 1) := by
    let Fe := F.filter (fun E => e ∈ E)
    have hdisj : (Fe : Set (Finset α)).PairwiseDisjoint (fun E => E.erase e) := by
      intro E hE D hD hED
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxE hxD
      have hne : x ≠ e := (Finset.mem_erase.mp hxE).1
      have hEF := (Finset.mem_filter.mp (Finset.mem_coe.mp hE)).1
      have hDF := (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).1
      have heE := (Finset.mem_filter.mp (Finset.mem_coe.mp hE)).2
      have heD := (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).2
      have h2 : ({x, e} : Finset α) ⊆ E ∩ D := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxE, Finset.mem_of_mem_erase hxD⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨heE, heD⟩
      have hc2 := Finset.card_le_card h2
      rw [Finset.card_pair hne] at hc2
      have hle := hlin E hEF D hDF hED
      omega
    have hbi_sub : Fe.biUnion (fun E => E.erase e) ⊆ U.erase e := by
      intro x hx
      obtain ⟨E, hE, hxE⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hxE).1, hsubU E (Finset.mem_filter.mp hE).1 (Finset.mem_of_mem_erase hxE)⟩
    have hmul : Fe.card * (m - 1) ≤ U.card - 1 := by
      calc
        Fe.card * (m - 1)
            = ∑ _E ∈ Fe, (m - 1) := by simp
        _ ≤ ∑ E ∈ Fe, (E.erase e).card := by
            apply Finset.sum_le_sum
            intro E hE
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hE).2]
            have := hsize E (Finset.mem_filter.mp hE).1
            omega
        _ = (Fe.biUnion (fun E => E.erase e)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (U.erase e).card := Finset.card_le_card hbi_sub
        _ = U.card - 1 := Finset.card_erase_of_mem he
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hP_sub : P ⊆ U.biUnion (fun e =>
      let Fe := F.filter (fun E => e ∈ E)
      (Fe ×ˢ Fe).filter (fun p => p.1 ≠ p.2)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_product.mp hp'.1).1
    have hp2 := (Finset.mem_product.mp hp'.1).2
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (p.1 ∩ p.2).card)
    have he1 := (Finset.mem_inter.mp he).1
    have he2 := (Finset.mem_inter.mp he).2
    refine Finset.mem_biUnion.mpr ⟨e, hsubU p.1 hp1 he1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp1, he1⟩, Finset.mem_filter.mpr ⟨hp2, he2⟩⟩, hp'.2.1⟩
  let d := (U.card - 1) / (m - 1)
  calc
    P.card ≤ (U.biUnion (fun e =>
        let Fe := F.filter (fun E => e ∈ E)
        (Fe ×ˢ Fe).filter (fun p => p.1 ≠ p.2))).card := Finset.card_le_card hP_sub
    _ ≤ ∑ e ∈ U, ((F.filter (fun E => e ∈ E) ×ˢ F.filter (fun E => e ∈ E)).filter
          (fun p => p.1 ≠ p.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ U, deg e * (deg e - 1) := by
          apply Finset.sum_le_sum
          intro e _
          exact le_of_eq (card_offDiag_product (F.filter (fun E => e ∈ E)))
    _ ≤ ∑ _e ∈ U, d * (d - 1) := by
          apply Finset.sum_le_sum
          intro e he
          have hde := hdeg_le e he
          exact Nat.mul_le_mul hde (Nat.sub_le_sub_right hde 1)
    _ = U.card * d * (d - 1) := by simp [mul_assoc]

/-! ### Part 3: Arithmetic for `m ≥ 7` -/

private lemma add_one_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by decide
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
      have ih1 := add_one_mul_choose_eq n k
      have ih2 := add_one_mul_choose_eq n (k + 1)
      have h1 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      have h2 : Nat.choose (n + 1 + 1) (k + 1 + 1) =
          Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
              (Nat.choose n k + Nat.choose n (k + 1)) := by rw [h1]; ring
        _ = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 2) * (k + 2) +
              Nat.choose (n + 1) (k + 1) := by rw [ih1, ih2, ← h1]
        _ = Nat.choose (n + 1 + 1) (k + 1 + 1) * (k + 1 + 1) := by rw [h2]; ring

private lemma central_binom_ineq :
    ∀ r : ℕ, 6 ≤ r → r * (2 * r) * (2 * r - 1) < Nat.choose (2 * r) r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
      rcases eq_or_lt_of_le hr with heq | hgt
      · have hr6 : r + 1 = 6 := by omega
        rw [hr6]
        decide
      · have hr6 : 6 ≤ r := by omega
        have hih := ih hr6
        have hstep1 : Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r + 1) (r + 1) := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
          have hsym : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
            rw [← Nat.choose_symm (show r + 1 ≤ 2 * r + 1 by omega)]
            congr 1
            omega
          rw [hsym]
          simp only [Nat.succ_eq_add_one]
          omega
        have hstep2 : (2 * r + 1) * Nat.choose (2 * r) r =
            Nat.choose (2 * r + 1) (r + 1) * (r + 1) :=
          add_one_mul_choose_eq (2 * r) r
        have hrec : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) =
            2 * (2 * r + 1) * Nat.choose (2 * r) r := by
          rw [hstep1]
          linarith
        have hmul : 2 * (2 * r + 1) * (r * (2 * r) * (2 * r - 1)) <
            (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) := by
          rw [hrec]
          exact Nat.mul_lt_mul_of_pos_left hih (by omega)
        have hpoly : (r + 1) * ((r + 1) * (2 * (r + 1)) * (2 * (r + 1) - 1)) ≤
            2 * (2 * r + 1) * (r * (2 * r) * (2 * r - 1)) := by
          have hsub1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
          rw [hsub1]
          have hinner : (r + 1) * (r + 1) * (2 * (r + 1)) ≤ 2 * (r * (2 * r) * (2 * r - 1)) := by
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr6
            rw [show 2 * (6 + t) - 1 = 11 + 2 * t by omega]
            nlinarith
          have hrew1 : (r + 1) * ((r + 1) * (2 * (r + 1)) * (2 * r + 1)) =
              ((r + 1) * (r + 1) * (2 * (r + 1))) * (2 * r + 1) := by ring
          have hrew2 : 2 * (2 * r + 1) * (r * (2 * r) * (2 * r - 1)) =
              (2 * (r * (2 * r) * (2 * r - 1))) * (2 * r + 1) := by ring
          rw [hrew1, hrew2]
          exact Nat.mul_le_mul_right _ hinner
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hpoly hmul)

/-! ### Part 4: Induced-edge, missing-edge, and good-triple helpers -/

private def vertsOf {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ E, v ∈ e)

private lemma vertsOf_subset_of_induced {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {E : Finset (Sym2 V)}
    (hE : E = inducedEdges G S) : vertsOf E ⊆ S := by
  intro v hv
  obtain ⟨e, heE, hve⟩ := (Finset.mem_filter.mp hv).2
  rw [hE] at heE
  exact (Finset.mem_filter.mp heE).2 v hve

private lemma inducedEdges_vertsOf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {E : Finset (Sym2 V)}
    (hE : E = inducedEdges G S) : inducedEdges G (vertsOf E) = E := by
  ext e
  simp only [inducedEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heG, hall⟩
    rw [hE]
    exact Finset.mem_filter.mpr ⟨heG, fun v hv => vertsOf_subset_of_induced G hE (hall v hv)⟩
  · intro heE
    have heG : e ∈ G.edgeFinset := by
      rw [hE] at heE
      exact (Finset.mem_filter.mp heE).1
    exact ⟨heG, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heE, hv⟩⟩

private lemma inducedEdges_subset_edgeFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdges G S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

private lemma inducedEdges_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (h : S ⊆ T) :
    inducedEdges G S ⊆ inducedEdges G T := by
  intro e he
  have he' := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he'.1, fun v hv => h (he'.2 v hv)⟩

private lemma inducedEdges_inter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    inducedEdges G (S ∩ T) = inducedEdges G S ∩ inducedEdges G T := by
  ext e
  simp only [inducedEdges, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨heG, h⟩
    exact ⟨⟨heG, fun v hv => (h v hv).1⟩,
      ⟨heG, fun v hv => (h v hv).2⟩⟩
  · rintro ⟨⟨heG, h1⟩, ⟨_, h2⟩⟩
    exact ⟨heG, fun v hv => ⟨h1 v hv, h2 v hv⟩⟩

private lemma inducedEdges_univ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G Finset.univ = G.edgeFinset := by
  ext e
  simp [inducedEdges]

private lemma card_inducedEdges_top {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) :
    (inducedEdges (⊤ : SimpleGraph V) U).card = Nat.choose U.card 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_nbij (fun e => e.toFinset)
  · intro e he
    have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj] using he'.1
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
      · intro w hw
        exact he'.2 w (Sym2.mem_toFinset.mp hw)
      · dsimp only
        rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [Sym2.toFinset_mk_eq] at heq
        have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
        have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        have hne1 : u₁ ≠ v₁ := by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj] using h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact (hne1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne1 rfl).elim
  · intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    refine ⟨s(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj, huv], ?_⟩), ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hsub (Finset.mem_insert_self _ _)
      · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · simp [Sym2.toFinset_mk_eq]

private lemma card_inducedEdges_le_choose_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (inducedEdges G U).card ≤ Nat.choose U.card 2 := by
  rw [← card_inducedEdges_top U]
  apply Finset.card_le_card
  intro e he
  have he' := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨?_, he'.2⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he'.1)
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj] using hne

private def missingEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  inducedEdges (⊤ : SimpleGraph V) U \ inducedEdges G U

private lemma inducedEdges_subset_top {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    inducedEdges G U ⊆ inducedEdges (⊤ : SimpleGraph V) U := by
  intro e he
  have he' := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨?_, he'.2⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he'.1)
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj] using hne

private lemma card_inducedEdges_add_missingEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (inducedEdges G U).card + (missingEdges G U).card = Nat.choose U.card 2 := by
  unfold missingEdges
  rw [Finset.card_sdiff_of_subset (inducedEdges_subset_top G U), card_inducedEdges_top U]
  have hle := card_inducedEdges_le_choose_two G U
  omega

private lemma missingEdges_subset_univ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    missingEdges G U ⊆ missingEdges G Finset.univ := by
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_sdiff.mpr ⟨inducedEdges_mono (⊤ : SimpleGraph V) (Finset.subset_univ U) h1, ?_⟩
  intro hG
  apply h2
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG).1, (Finset.mem_filter.mp h1).2⟩

private lemma missingEdges_inter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U₁ U₂ : Finset V) :
    missingEdges G U₁ ∩ missingEdges G U₂ ⊆ missingEdges G (U₁ ∩ U₂) := by
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
  obtain ⟨ht1, hg1⟩ := Finset.mem_sdiff.mp h1
  obtain ⟨ht2, _⟩ := Finset.mem_sdiff.mp h2
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [inducedEdges_inter]
    exact Finset.mem_inter.mpr ⟨ht1, ht2⟩
  · intro hg
    exact hg1 (inducedEdges_mono G Finset.inter_subset_left hg)

private lemma card_adj_eq_card_incident {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {v : V} (hv : v ∈ U) :
    (U.filter (fun w => G.Adj v w)).card = ((inducedEdges G U).filter (fun e => v ∈ e)).card := by
  apply Finset.card_nbij (fun w => s(v, w))
  · intro w hw
    have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hw'.2, ?_⟩, Sym2.mem_mk_left v w⟩)
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hv
    · exact hw'.1
  · intro w₁ _ w₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he_mem
    have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he_mem)
    have he2 := Finset.mem_filter.mp he1.1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he2.1
      rcases Sym2.mem_iff.mp he1.2 with rfl | rfl
      · exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨he2.2 b (Sym2.mem_mk_right _ b), hab⟩), rfl⟩
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨he2.2 a (Sym2.mem_mk_left a _), hab.symm⟩), Sym2.eq_swap⟩

private def goodTriples {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Finset V) :=
  (U.powersetCard 3).filter (fun T => 2 ≤ (inducedEdges G T).card)

private lemma disjoint_goodTriples {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    (hinter : (inducedEdges G U₁ ∩ inducedEdges G U₂).card ≤ 1) :
    Disjoint (goodTriples G U₁) (goodTriples G U₂) := by
  rw [Finset.disjoint_left]
  intro T hT1 hT2
  have h1 := Finset.mem_filter.mp hT1
  have h2 := Finset.mem_filter.mp hT2
  have hsub1 : T ⊆ U₁ := (Finset.mem_powersetCard.mp h1.1).1
  have hsub2 : T ⊆ U₂ := (Finset.mem_powersetCard.mp h2.1).1
  have he : inducedEdges G T ⊆ inducedEdges G U₁ ∩ inducedEdges G U₂ := by
    intro e heT
    exact Finset.mem_inter.mpr ⟨inducedEdges_mono G hsub1 heT, inducedEdges_mono G hsub2 heT⟩
  have hle := Finset.card_le_card he
  omega

private lemma goodTriples_linear_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (U.card - 2) * (inducedEdges G U).card ≤
      2 * (goodTriples G U).card + Nat.choose U.card 3 := by
  have hsum_eq :
      (∑ T ∈ U.powersetCard 3, (inducedEdges G T).card) =
        (U.card - 2) * (inducedEdges G U).card := by
    have hrew : ∀ T ∈ U.powersetCard 3,
        (inducedEdges G T).card =
          ∑ e ∈ inducedEdges G U, if e ∈ inducedEdges G T then 1 else 0 := by
      intro T hT
      have hsub : inducedEdges G T ⊆ inducedEdges G U :=
        inducedEdges_mono G (Finset.mem_powersetCard.mp hT).1
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨hsub he, he⟩, And.right⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hper : ∀ e ∈ inducedEdges G U,
        (∑ T ∈ U.powersetCard 3, if e ∈ inducedEdges G T then 1 else 0) = U.card - 2 := by
      intro e he
      have he' := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he'.1)
        have huU : u ∈ U := he'.2 u (Sym2.mem_mk_left u v)
        have hvU : v ∈ U := he'.2 v (Sym2.mem_mk_right u v)
        rw [← Finset.card_filter]
        have hbij : ((U.erase u).erase v).card =
            ((U.powersetCard 3).filter (fun T => s(u, v) ∈ inducedEdges G T)).card := by
          apply Finset.card_nbij (fun w => insert w ({u, v} : Finset V))
          · intro w hw
            have hw0 := Finset.mem_coe.mp hw
            have hne_v : w ≠ v := (Finset.mem_erase.mp hw0).1
            have hw1 := (Finset.mem_erase.mp hw0).2
            have hne_u : w ≠ u := (Finset.mem_erase.mp hw1).1
            have hwU : w ∈ U := (Finset.mem_erase.mp hw1).2
            have hwnot : w ∉ ({u, v} : Finset V) := by simp [hne_u, hne_v]
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩)
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem hwnot, Finset.card_pair huv]
            · refine Finset.mem_filter.mpr ⟨he'.1, fun z hz => ?_⟩
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
          · intro w₁ hw₁ w₂ _ heq
            have hw₁0 := Finset.mem_coe.mp hw₁
            have h1v : w₁ ≠ v := (Finset.mem_erase.mp hw₁0).1
            have h1u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁0).2).1
            dsimp only at heq
            have hmem : w₁ ∈ insert w₂ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self w₁ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · exact (h1u rfl).elim
            · exact (h1v rfl).elim
          · intro T hT
            have hT' := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
            have hTU := (Finset.mem_powersetCard.mp hT'.1).1
            have hT3 := (Finset.mem_powersetCard.mp hT'.1).2
            have huT : u ∈ T := (Finset.mem_filter.mp hT'.2).2 u (Sym2.mem_mk_left u v)
            have hvT : v ∈ T := (Finset.mem_filter.mp hT'.2).2 v (Sym2.mem_mk_right u v)
            have hc1 : ((T.erase u).erase v).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvT⟩),
                Finset.card_erase_of_mem huT, hT3]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
            have hw_mem : w ∈ (T.erase u).erase v := hw_eq ▸ Finset.mem_singleton_self w
            have hne_v : w ≠ v := (Finset.mem_erase.mp hw_mem).1
            have hne_u : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
            have hwT : w ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
            refine ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_v, Finset.mem_erase.mpr ⟨hne_u, hTU hwT⟩⟩), ?_⟩
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> assumption
            · intro hzT
              by_cases hzu : z = u
              · exact Or.inr (Or.inl hzu)
              · by_cases hzv : z = v
                · exact Or.inr (Or.inr hzv)
                · left
                  have hz_in : z ∈ (T.erase u).erase v :=
                    Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzT⟩⟩
                  rw [hw_eq, Finset.mem_singleton] at hz_in
                  exact hz_in
        rw [← hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvU⟩),
          Finset.card_erase_of_mem huU]
        omega
    rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := U.powersetCard 3)
    (p := fun T => 2 ≤ (inducedEdges G T).card) (f := fun T => (inducedEdges G T).card)
  rw [← hsplit]
  have hgood_le : (∑ T ∈ goodTriples G U, (inducedEdges G T).card) ≤ 3 * (goodTriples G U).card := by
    calc
      (∑ T ∈ goodTriples G U, (inducedEdges G T).card)
          ≤ ∑ _T ∈ goodTriples G U, 3 := by
            apply Finset.sum_le_sum
            intro T hT
            have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
            have hle := card_inducedEdges_le_choose_two G T
            rw [hT3] at hle
            exact hle.trans (by decide)
      _ = 3 * (goodTriples G U).card := by simp [mul_comm]
  have hbad_le :
      (∑ T ∈ (U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card),
          (inducedEdges G T).card) ≤
        ((U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card)).card := by
    calc
      _ ≤ ∑ _T ∈ (U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card), 1 := by
            apply Finset.sum_le_sum
            intro T hT
            have hlt := (Finset.mem_filter.mp hT).2
            omega
      _ = _ := by simp
  have hcards := Finset.card_filter_add_card_filter_not (s := U.powersetCard 3)
    (p := fun T => 2 ≤ (inducedEdges G T).card)
  rw [Finset.card_powersetCard] at hcards
  change (∑ T ∈ goodTriples G U, (inducedEdges G T).card) +
      (∑ T ∈ (U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card),
        (inducedEdges G T).card) ≤ _
  change (goodTriples G U).card +
      ((U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card)).card =
    Nat.choose U.card 3 at hcards
  omega

private lemma goodTriples_ge_of_star {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {x : V} (hx : x ∈ U) :
    Nat.choose (U.filter (fun y => G.Adj x y)).card 2 ≤ (goodTriples G U).card := by
  let N := U.filter (fun y => G.Adj x y)
  rw [← Finset.card_powersetCard]
  have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
  have hcard : (N.powersetCard 2).card ≤ (goodTriples G U).card := by
    apply Finset.card_le_card_of_injOn (fun P => insert x P)
    · intro P hP
      obtain ⟨hPN, hP2⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP)
      obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hP2
      have hyN : y ∈ N := hPN (Finset.mem_insert_self y {z})
      have hzN : z ∈ N := hPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hyU : y ∈ U := (Finset.mem_filter.mp hyN).1
      have hzU : z ∈ U := (Finset.mem_filter.mp hzN).1
      have hxy : G.Adj x y := (Finset.mem_filter.mp hyN).2
      have hxz : G.Adj x z := (Finset.mem_filter.mp hzN).2
      have hxnot : x ∉ ({y, z} : Finset V) := fun h => hxN (hPN h)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩)
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem hxnot, Finset.card_pair hyz]
      · have hne_e : s(x, y) ≠ s(x, z) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hyz h2
          · exact G.ne_of_adj hxz h1
        have hsub : ({s(x, y), s(x, z)} : Finset (Sym2 V)) ⊆ inducedEdges G (insert x {y, z}) := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
          · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxz, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne_e] at hc
        exact hc
    · intro P₁ hP₁ P₂ hP₂ heq
      have hx1 : x ∉ P₁ := fun h => hxN ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP₁)).1 h)
      have hx2 : x ∉ P₂ := fun h => hxN ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP₂)).1 h)
      have h1 := congrArg (fun S => S.erase x) heq
      simpa only [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
  exact hcard

private lemma goodTriples_u4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (hU : U.card = 4) (he : 4 ≤ (inducedEdges G U).card) :
    3 ≤ (goodTriples G U).card ∧ (5 ≤ (inducedEdges G U).card → 4 ≤ (goodTriples G U).card) := by
  have hm := card_inducedEdges_add_missingEdges G U
  rw [hU] at hm
  have hch42 : Nat.choose 4 2 = 6 := by decide
  rw [hch42] at hm
  let Bad := (U.powersetCard 3).filter (fun T => ¬ 2 ≤ (inducedEdges G T).card)
  have hbad_def : (goodTriples G U).card + Bad.card = 4 := by
    have h := Finset.card_filter_add_card_filter_not (s := U.powersetCard 3)
      (p := fun T => 2 ≤ (inducedEdges G T).card)
    rw [Finset.card_powersetCard, hU] at h
    exact h.trans (by decide)
  have hbad_miss : ∀ T ∈ Bad, 2 ≤ (missingEdges G T).card := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hT3 := (Finset.mem_powersetCard.mp hT'.1).2
    have hmt := card_inducedEdges_add_missingEdges G T
    rw [hT3] at hmt
    have hch32 : Nat.choose 3 2 = 3 := by decide
    rw [hch32] at hmt
    omega
  have hsub_miss : ∀ T ∈ Bad, missingEdges G T ⊆ missingEdges G U := by
    intro T hT e heT
    have hTU := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    obtain ⟨ht, hg⟩ := Finset.mem_sdiff.mp heT
    refine Finset.mem_sdiff.mpr ⟨inducedEdges_mono (⊤ : SimpleGraph V) hTU ht, fun hGU => hg ?_⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hGU).1, (Finset.mem_filter.mp ht).2⟩
  constructor
  · suffices hle : Bad.card ≤ 1 by omega
    by_contra hgt
    obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Bad.card)
    have hm1 : (missingEdges G T₁).card = 2 := by
      have h1 := hbad_miss T₁ hT₁
      have h2 := Finset.card_le_card (hsub_miss T₁ hT₁)
      omega
    have hm2 : (missingEdges G T₂).card = 2 := by
      have h1 := hbad_miss T₂ hT₂
      have h2 := Finset.card_le_card (hsub_miss T₂ hT₂)
      omega
    have hmU : (missingEdges G U).card = 2 := by
      have h1 := hbad_miss T₁ hT₁
      have h2 := Finset.card_le_card (hsub_miss T₁ hT₁)
      omega
    have heq1 : missingEdges G T₁ = missingEdges G U :=
      Finset.eq_of_subset_of_card_le (hsub_miss T₁ hT₁) (by omega)
    have heq2 : missingEdges G T₂ = missingEdges G U :=
      Finset.eq_of_subset_of_card_le (hsub_miss T₂ hT₂) (by omega)
    have hinter_m : missingEdges G U ⊆ missingEdges G (T₁ ∩ T₂) := by
      have h := missingEdges_inter G T₁ T₂
      rw [heq1, heq2, Finset.inter_self] at h
      exact h
    have hT12_card : (T₁ ∩ T₂).card ≤ 2 := by
      have hT1_3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).2
      have hT2_3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).2
      by_contra hge
      have hle1 : (T₁ ∩ T₂).card ≤ T₁.card := Finset.card_le_card Finset.inter_subset_left
      have heq12 : T₁ ∩ T₂ = T₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq21 : T₁ ∩ T₂ = T₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (heq12.symm.trans heq21)
    have hc_inter : (missingEdges G (T₁ ∩ T₂)).card ≤ Nat.choose (T₁ ∩ T₂).card 2 := by
      have h := card_inducedEdges_add_missingEdges G (T₁ ∩ T₂)
      omega
    have hch_le : Nat.choose (T₁ ∩ T₂).card 2 ≤ 1 := by
      have := Nat.choose_le_choose 2 hT12_card
      exact this.trans (by decide)
    have h2le := Finset.card_le_card hinter_m
    omega
  · intro he5
    suffices h0 : Bad.card = 0 by omega
    by_contra hne0
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < Bad.card)
    have h1 := hbad_miss T hT
    have h2 := Finset.card_le_card (hsub_miss T hT)
    omega

private lemma goodTriples_u5_e5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (hU : U.card = 5) (he : 5 ≤ (inducedEdges G U).card) :
    4 ≤ (goodTriples G U).card := by
  let deg (v : V) : ℕ := (U.filter (fun w => G.Adj v w)).card
  have hhand : ∑ v ∈ U, deg v = 2 * (inducedEdges G U).card := by
    have h1 : ∑ v ∈ U, deg v =
        ∑ v ∈ U, ∑ e ∈ inducedEdges G U, if v ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      dsimp only [deg]
      rw [← Finset.card_filter]
      exact card_adj_eq_card_incident G hv
    rw [h1, Finset.sum_comm]
    have hper : ∀ e ∈ inducedEdges G U, (∑ v ∈ U, if v ∈ e then 1 else 0) = 2 := by
      intro e he_mem
      have he' := Finset.mem_filter.mp he_mem
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he'.1)
        have haU : a ∈ U := he'.2 a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U := he'.2 b (Sym2.mem_mk_right a b)
        rw [← Finset.card_filter]
        have hfilt : U.filter (fun v => v ∈ s(a, b)) = ({a, b} : Finset V) := by
          ext v
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl)
            · exact ⟨haU, Or.inl rfl⟩
            · exact ⟨hbU, Or.inr rfl⟩
        rw [hfilt, Finset.card_pair hab]
    rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases h4 : ∃ v ∈ U, 4 ≤ deg v
  · obtain ⟨v, hv, hdv⟩ := h4
    have hc := goodTriples_ge_of_star G hv
    have hch : 6 ≤ Nat.choose (deg v) 2 :=
      (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 hdv)
    exact (by omega : 4 ≤ 6).trans (hch.trans hc)
  · push Not at h4
    by_cases h3 : ∃ v ∈ U, deg v = 3
    · obtain ⟨v, hv, hdv⟩ := h3
      let N := U.filter (fun w => G.Adj v w)
      have hNcard : N.card = 3 := hdv
      have hvN : v ∉ N := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
      have hNU : N ⊆ U := Finset.filter_subset _ _
      let S3 : Finset (Finset V) := (N.powersetCard 2).image (fun P => insert v P)
      have hS3_sub : S3 ⊆ goodTriples G U := by
        intro T hT
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨hPN, hP2⟩ := Finset.mem_powersetCard.mp hP
        obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hP2
        have hyN : y ∈ N := hPN (Finset.mem_insert_self y {z})
        have hzN : z ∈ N := hPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
        have hyU : y ∈ U := (Finset.mem_filter.mp hyN).1
        have hzU : z ∈ U := (Finset.mem_filter.mp hzN).1
        have hvy : G.Adj v y := (Finset.mem_filter.mp hyN).2
        have hvz : G.Adj v z := (Finset.mem_filter.mp hzN).2
        have hvnot : v ∉ ({y, z} : Finset V) := fun h => hvN (hPN h)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem hvnot, Finset.card_pair hyz]
        · have hne_e : s(v, y) ≠ s(v, z) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hyz h2
            · exact G.ne_of_adj hvz h1
          have hsub : ({s(v, y), s(v, z)} : Finset (Sym2 V)) ⊆ inducedEdges G (insert v {y, z}) := by
            intro e he_m
            simp only [Finset.mem_insert, Finset.mem_singleton] at he_m
            rcases he_m with rfl | rfl
            · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvy, fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
            · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvz, fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne_e] at hc
          exact hc
      have hS3_card : S3.card = 3 := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_powersetCard, hNcard]
          decide
        · intro P₁ hP₁ P₂ hP₂ heq
          have h1 : v ∉ P₁ := fun h => hvN ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP₁)).1 h)
          have h2 : v ∉ P₂ := fun h => hvN ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP₂)).1 h)
          have he' := congrArg (fun S => S.erase v) heq
          simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using he'
      let incV := (inducedEdges G U).filter (fun e => v ∈ e)
      have hincV : incV.card = 3 := by
        have hbij := card_adj_eq_card_incident G hv
        dsimp only [incV]
        dsimp only [deg] at hdv
        omega
      let rem := (inducedEdges G U).filter (fun e => v ∉ e)
      have hrem : 2 ≤ rem.card := by
        have hs := Finset.card_filter_add_card_filter_not (s := inducedEdges G U) (fun e => v ∈ e)
        dsimp only [rem]
        dsimp only [incV] at hincV
        omega
      by_cases hN2 : 2 ≤ (inducedEdges G N).card
      · have hN_good : N ∈ goodTriples G U :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hNU, hNcard⟩, hN2⟩
        have hN_not : N ∉ S3 := by
          intro hmem
          obtain ⟨P, _, hPeq⟩ := Finset.mem_image.mp hmem
          exact hvN (hPeq ▸ Finset.mem_insert_self v P)
        have hsub : insert N S3 ⊆ goodTriples G U := Finset.insert_subset hN_good hS3_sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hN_not, hS3_card] at hc
        exact hc
      · have hrem_sub : ∃ e ∈ rem, e ∉ inducedEdges G N := by
          by_contra hall
          push Not at hall
          have hc := Finset.card_le_card (show rem ⊆ inducedEdges G N from hall)
          omega
        obtain ⟨e, he_rem, he_notN⟩ := hrem_sub
        have he_ind := (Finset.mem_filter.mp he_rem).1
        have hv_not_e := (Finset.mem_filter.mp he_rem).2
        have hU_rest : (U \ insert v N).card = 1 := by
          have hsub_vN : insert v N ⊆ U := Finset.insert_subset hv hNU
          rw [Finset.card_sdiff_of_subset hsub_vN, Finset.card_insert_of_notMem hvN, hU, hNcard]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hU_rest
        have hw_mem : w ∈ U \ insert v N := hw_eq ▸ Finset.mem_singleton_self w
        have hwU : w ∈ U := (Finset.mem_sdiff.mp hw_mem).1
        have hw_not_vN : w ∉ insert v N := (Finset.mem_sdiff.mp hw_mem).2
        have hw_ne_v : w ≠ v := fun h => hw_not_vN (h ▸ Finset.mem_insert_self v N)
        have hw_not_N : w ∉ N := fun h => hw_not_vN (Finset.mem_insert_of_mem h)
        have hmem_other : ∀ z ∈ U, z ≠ v → z ∉ N → z = w := by
          intro z hzU hzv hzN
          have hz_in : z ∈ U \ insert v N := Finset.mem_sdiff.mpr ⟨hzU, by simp [hzv, hzN]⟩
          rw [hw_eq, Finset.mem_singleton] at hz_in
          exact hz_in
        induction e using Sym2.ind with
        | _ a b =>
          have he_f := Finset.mem_filter.mp he_ind
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_f.1
          have haU : a ∈ U := he_f.2 a (Sym2.mem_mk_left a b)
          have hbU : b ∈ U := he_f.2 b (Sym2.mem_mk_right a b)
          have hav : a ≠ v := fun h => hv_not_e (h ▸ Sym2.mem_mk_left a b)
          have hbv : b ≠ v := fun h => hv_not_e (h ▸ Sym2.mem_mk_right a b)
          have hnot_both : ¬ (a ∈ N ∧ b ∈ N) := by
            rintro ⟨haN, hbN⟩
            apply he_notN
            refine Finset.mem_filter.mpr ⟨he_f.1, fun z hz => ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          have hpair_aw : ∃ y ∈ N, G.Adj y w := by
            by_cases haN : a ∈ N
            · have hbN : b ∉ N := fun hbN => hnot_both ⟨haN, hbN⟩
              have hbw : b = w := hmem_other b hbU hbv hbN
              exact ⟨a, haN, hbw ▸ hab⟩
            · have haw : a = w := hmem_other a haU hav haN
              have hbN : b ∈ N := by
                by_contra hbN
                have hbw : b = w := hmem_other b hbU hbv hbN
                exact G.ne_of_adj hab (haw.trans hbw.symm)
              exact ⟨b, hbN, haw ▸ hab.symm⟩
          obtain ⟨y, hyN, hyw⟩ := hpair_aw
          have hyU : y ∈ U := (Finset.mem_filter.mp hyN).1
          have hvy : G.Adj v y := (Finset.mem_filter.mp hyN).2
          have hy_ne_v : y ≠ v := (G.ne_of_adj hvy).symm
          have hy_ne_w : y ≠ w := G.ne_of_adj hyw
          let T4 : Finset V := {v, y, w}
          have hT4_good : T4 ∈ goodTriples G U := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
            · intro z hz
              simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · dsimp only [T4]
              rw [Finset.card_insert_of_notMem (by simp [hy_ne_v.symm, hw_ne_v.symm]),
                Finset.card_pair hy_ne_w]
            · have hne_e : s(v, y) ≠ s(y, w) := by
                intro heq
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hy_ne_v h1.symm
                · exact hw_ne_v h1.symm
              have hsub : ({s(v, y), s(y, w)} : Finset (Sym2 V)) ⊆ inducedEdges G T4 := by
                intro e' he'
                simp only [Finset.mem_insert, Finset.mem_singleton] at he'
                rcases he' with rfl | rfl
                · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvy, fun z hz => ?_⟩
                  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [T4]
                · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hyw, fun z hz => ?_⟩
                  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [T4]
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hne_e] at hc
              exact hc
          have hT4_not : T4 ∉ S3 := by
            intro hmem
            obtain ⟨P, hP, hPeq⟩ := Finset.mem_image.mp hmem
            have hw_in : w ∈ insert v P := hPeq ▸ (by simp [T4])
            rcases Finset.mem_insert.mp hw_in with h | h
            · exact hw_ne_v h
            · exact hw_not_N ((Finset.mem_powersetCard.mp hP).1 h)
          have hsub : insert T4 S3 ⊆ goodTriples G U := Finset.insert_subset hT4_good hS3_sub
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hT4_not, hS3_card] at hc
          exact hc
    · push Not at h3
      have hdeg_le2 : ∀ v ∈ U, deg v ≤ 2 := fun v hv => by
        have h1 := h4 v hv
        have h2 := h3 v hv
        omega
      have hdeg_eq2 : ∀ v ∈ U, deg v = 2 := by
        intro v hv
        by_contra hne
        have hlt : deg v ≤ 1 := by have := hdeg_le2 v hv; omega
        have hsum_le : ∑ x ∈ U, deg x ≤ 9 := by
          rw [← Finset.add_sum_erase _ _ hv]
          have hrest : ∑ x ∈ U.erase v, deg x ≤ ∑ _x ∈ U.erase v, 2 :=
            Finset.sum_le_sum (fun x hx => hdeg_le2 x (Finset.mem_of_mem_erase hx))
          rw [Finset.sum_const, Finset.card_erase_of_mem hv, hU] at hrest
          simp only [smul_eq_mul] at hrest
          omega
        omega
      have hno_tri : ∀ T ∈ U.powersetCard 3, (inducedEdges G T).card ≤ 2 := by
        intro T hT
        by_contra hgt
        have hTsub := (Finset.mem_powersetCard.mp hT).1
        have hT3 := (Finset.mem_powersetCard.mp hT).2
        have hT_eq3 : (inducedEdges G T).card = 3 := by
          have hle := card_inducedEdges_le_choose_two G T
          rw [hT3] at hle
          have hch : Nat.choose 3 2 = 3 := by decide
          omega
        have hT_all : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
          intro x hx y hy hxy
          by_contra hnadj
          have hm := card_inducedEdges_add_missingEdges G T
          have hpos : 0 < (missingEdges G T).card := by
            refine Finset.card_pos.mpr ⟨s(x, y), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
            · refine Finset.mem_filter.mpr
                ⟨by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj, hxy], fun z hz => ?_⟩
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            · intro hmem
              exact hnadj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hmem).1)
          rw [hT3, hT_eq3] at hm
          have hch : Nat.choose 3 2 = 3 := by decide
          omega
        have hrest_card : (U \ T).card = 2 := by
          rw [Finset.card_sdiff_of_subset hTsub, hU, hT3]
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (U \ T).card)
        have haU : a ∈ U := (Finset.mem_sdiff.mp ha).1
        have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
        have hdeg_a : deg a = 2 := hdeg_eq2 a haU
        have hNa_sub : U.filter (fun w => G.Adj a w) ⊆ (U \ T).erase a := by
          intro w hw
          have hwU := (Finset.mem_filter.mp hw).1
          have haw := (Finset.mem_filter.mp hw).2
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj haw).symm, Finset.mem_sdiff.mpr ⟨hwU, ?_⟩⟩
          intro hwT
          have hsub_w : insert a (T.erase w) ⊆ U.filter (fun z => G.Adj w z) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨haU, haw.symm⟩
            · exact Finset.mem_filter.mpr ⟨hTsub (Finset.mem_of_mem_erase hz'),
                hT_all w hwT z (Finset.mem_of_mem_erase hz') (Finset.mem_erase.mp hz').1.symm⟩
          have hc := Finset.card_le_card hsub_w
          rw [Finset.card_insert_of_notMem (fun h => haT (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hwT, hT3] at hc
          have hdw := hdeg_eq2 w hwU
          dsimp only [deg] at hdw
          omega
        have hc := Finset.card_le_card hNa_sub
        rw [Finset.card_erase_of_mem ha, hrest_card] at hc
        dsimp only [deg] at hdeg_a
        omega
      let f : V → Finset V := fun v => insert v (U.filter (fun w => G.Adj v w))
      have hgood_f : ∀ v ∈ U, f v ∈ goodTriples G U := by
          intro v hv
          have hdv := hdeg_eq2 v hv
          obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp hdv
          have hyN : y ∈ U.filter (fun w => G.Adj v w) := hyz_eq ▸ Finset.mem_insert_self y {z}
          have hzN : z ∈ U.filter (fun w => G.Adj v w) := hyz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          have hvy : G.Adj v y := (Finset.mem_filter.mp hyN).2
          have hvz : G.Adj v z := (Finset.mem_filter.mp hzN).2
          have hvnot : v ∉ U.filter (fun w => G.Adj v w) := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hv
            · exact (Finset.mem_filter.mp hx').1
          · dsimp only [f]
            dsimp only [deg] at hdv
            rw [Finset.card_insert_of_notMem hvnot, hdv]
          · have hne_e : s(v, y) ≠ s(v, z) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hyz h2
              · exact G.ne_of_adj hvz h1
            have hsub : ({s(v, y), s(v, z)} : Finset (Sym2 V)) ⊆ inducedEdges G (f v) := by
              intro e he_m
              simp only [Finset.mem_insert, Finset.mem_singleton] at he_m
              rcases he_m with rfl | rfl
              · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvy, fun x hx => ?_⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hyN
              · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvz, fun x hx => ?_⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hzN
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne_e] at hc
            exact hc
      have hinj : Set.InjOn f (U : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hv₁' : v₁ ∈ U := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ U := Finset.mem_coe.mp hv₂
        by_contra hne
        have hv₂_in : v₂ ∈ f v₁ := heq ▸ Finset.mem_insert_self v₂ _
        have hv₁₂ : G.Adj v₁ v₂ := by
          rcases Finset.mem_insert.mp hv₂_in with h | h
          · exact (hne h.symm).elim
          · exact (Finset.mem_filter.mp h).2
        have hdv1 := hdeg_eq2 v₁ hv₁'
        have hmem_v2 : v₂ ∈ U.filter (fun w => G.Adj v₁ w) := Finset.mem_filter.mpr ⟨hv₂', hv₁₂⟩
        have hc1 : ((U.filter (fun w => G.Adj v₁ w)).erase v₂).card = 1 := by
          dsimp only [deg] at hdv1
          rw [Finset.card_erase_of_mem hmem_v2, hdv1]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
        have hz_mem : z ∈ (U.filter (fun w => G.Adj v₁ w)).erase v₂ := hz_eq ▸ Finset.mem_singleton_self z
        have hzv2 : z ≠ v₂ := (Finset.mem_erase.mp hz_mem).1
        have hz1 : G.Adj v₁ z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz_mem).2).2
        have hzv1 : z ≠ v₁ := (G.ne_of_adj hz1).symm
        have hz_in_f2 : z ∈ f v₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mp hz_mem).2
        have hz2 : G.Adj v₂ z := by
          rcases Finset.mem_insert.mp hz_in_f2 with h | h
          · exact (hzv2 h).elim
          · exact (Finset.mem_filter.mp h).2
        have hT3_sub : ({s(v₁, v₂), s(v₁, z), s(v₂, z)} : Finset (Sym2 V)) ⊆ inducedEdges G (f v₁) := by
          intro e he_m
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_m
          rcases he_m with rfl | rfl | rfl
          · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hv₁₂, fun x hx => ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hmem_v2
          · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hz1, fun x hx => ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp hz_mem).2
          · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hz2, fun x hx => ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_insert_of_mem hmem_v2
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp hz_mem).2
        have he12 : s(v₁, v₂) ≠ s(v₁, z) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hzv2 h'.symm
          · exact hzv1 h'.symm
        have he13 : s(v₁, v₂) ≠ s(v₂, z) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hne h'
          · exact hzv1 h'.symm
        have he23 : s(v₁, z) ≠ s(v₂, z) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hne h'
          · exact hzv1 h'.symm
        have hc3 := Finset.card_le_card hT3_sub
        rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23] at hc3
        have hle2 := hno_tri (f v₁) (Finset.mem_filter.mp (hgood_f v₁ hv₁')).1
        omega
      have hc := Finset.card_le_card_of_injOn f (fun v hv => Finset.mem_coe.mpr (hgood_f v (Finset.mem_coe.mp hv))) hinj
      rw [hU] at hc
      omega

/-! ### Part 5: Explicit two-`C_5` cover for `m = 3` when `N ≥ 7` -/

private def k5Edges : Finset (Sym2 (Fin 5)) :=
  {s((0 : Fin 5), 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

private lemma mem_inducedEdges_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (e : Sym2 V) :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S :=
  Finset.mem_filter

private lemma top_fin5_edgeFinset_eq : (⊤ : SimpleGraph (Fin 5)).edgeFinset = k5Edges := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    revert a b
    decide

private lemma inducedEdges_top_erase_eq (v : Fin 5) :
    inducedEdges (⊤ : SimpleGraph (Fin 5)) (Finset.univ.erase v) =
      k5Edges.filter (fun e => v ∉ e) := by
  ext e
  simp only [inducedEdges, top_fin5_edgeFinset_eq, Finset.mem_filter, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨he, hall⟩
    exact ⟨he, fun hv => hall v hv rfl⟩
  · rintro ⟨he, hv⟩
    exact ⟨he, fun u hu huv => hv (huv ▸ hu)⟩

private def c5Edges1 : Finset (Sym2 (Fin 5)) :=
  {s((0 : Fin 5), 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}

private def c5Edges2 : Finset (Sym2 (Fin 5)) :=
  {s((0 : Fin 5), 1), s(1, 2), s(2, 4), s(4, 3), s(3, 0)}

private def c5Color1 (e : Sym2 (Fin 5)) : Bool := decide (e ∈ c5Edges1)
private def c5Color2 (e : Sym2 (Fin 5)) : Bool := decide (e ∈ c5Edges2)

private def badEdgesFor (c : Sym2 (Fin 5) → Bool) (v : Fin 5) (b : Bool) : Finset (Sym2 (Fin 5)) :=
  (k5Edges.filter (fun e => v ∉ e)).filter (fun e => c e = !b)

private lemma c5_no_mono_tri_aux :
    ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
      (c5Color1 s(a, b) ≠ c5Color1 s(b, c) ∨ c5Color1 s(a, b) ≠ c5Color1 s(a, c)) ∧
      (c5Color2 s(a, b) ≠ c5Color2 s(b, c) ∨ c5Color2 s(a, b) ≠ c5Color2 s(a, c)) := by
  decide

private lemma c5_no_mono_tri :
    ∀ T : Finset (Fin 5), T.card = 3 →
      (∃ e₁ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T,
        ∃ e₂ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T, c5Color1 e₁ ≠ c5Color1 e₂) ∧
      (∃ e₁ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T,
        ∃ e₂ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T, c5Color2 e₁ ≠ c5Color2 e₂) := by
  intro T hT3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  have hab_mem : s(a, b) ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) {a, b, c} := by
    refine (mem_inducedEdges_iff (⊤ : SimpleGraph (Fin 5)) {a, b, c} s(a, b)).mpr ⟨?_, fun z hz => ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hab
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  have hbc_mem : s(b, c) ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) {a, b, c} := by
    refine (mem_inducedEdges_iff (⊤ : SimpleGraph (Fin 5)) {a, b, c} s(b, c)).mpr ⟨?_, fun z hz => ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hbc
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  have hac_mem : s(a, c) ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) {a, b, c} := by
    refine (mem_inducedEdges_iff (⊤ : SimpleGraph (Fin 5)) {a, b, c} s(a, c)).mpr ⟨?_, fun z hz => ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hac
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  have haux := c5_no_mono_tri_aux a b c hab hbc hac
  constructor
  · rcases haux.1 with h | h
    · exact ⟨s(a, b), hab_mem, s(b, c), hbc_mem, h⟩
    · exact ⟨s(a, b), hab_mem, s(a, c), hac_mem, h⟩
  · rcases haux.2 with h | h
    · exact ⟨s(a, b), hab_mem, s(b, c), hbc_mem, h⟩
    · exact ⟨s(a, b), hab_mem, s(a, c), hac_mem, h⟩

private lemma c5_color_counts :
    (∀ b : Bool, (k5Edges.filter (fun e => c5Color1 e = b)).card = 5) ∧
    (∀ b : Bool, (k5Edges.filter (fun e => c5Color2 e = b)).card = 5) := by
  decide

private lemma c5_bad_card :
    (∀ (v : Fin 5) (b : Bool), (badEdgesFor c5Color1 v b).card = 3) ∧
    (∀ (v : Fin 5) (b : Bool), (badEdgesFor c5Color2 v b).card = 3) := by
  decide

private lemma c5_bad_disjoint :
    ∀ (v₁ v₂ : Fin 5) (b₁ b₂ : Bool),
      badEdgesFor c5Color1 v₁ b₁ ≠ badEdgesFor c5Color2 v₂ b₂ := by
  decide

private lemma exists_good_c5_coloring (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hN : 7 ≤ G.edgeFinset.card) :
    ∃ c : Sym2 (Fin 5) → Bool,
      ∀ S : Finset (Fin 5), 3 ≤ (inducedEdges G S).card →
        ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y := by
  have hmiss_le : (missingEdges G Finset.univ).card ≤ 3 := by
    have hm := card_inducedEdges_add_missingEdges G Finset.univ
    rw [inducedEdges_univ, Finset.card_univ, Fintype.card_fin] at hm
    have hch : Nat.choose 5 2 = 10 := by decide
    rw [hch] at hm
    omega
  have hfail_imp : ∀ (c : Sym2 (Fin 5) → Bool),
      (∀ T : Finset (Fin 5), T.card = 3 →
        ∃ e₁ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T,
          ∃ e₂ ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) T, c e₁ ≠ c e₂) →
      (∀ b : Bool, (k5Edges.filter (fun e => c e = b)).card = 5) →
      (∀ (v : Fin 5) (b : Bool), (badEdgesFor c v b).card = 3) →
      (¬ ∀ S : Finset (Fin 5), 3 ≤ (inducedEdges G S).card →
          ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y) →
      ∃ (v : Fin 5) (b : Bool), badEdgesFor c v b = missingEdges G Finset.univ := by
    intro c htri hcnt hbad hfail
    push Not at hfail
    obtain ⟨S, hS3, hmono⟩ := hfail
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (inducedEdges G S).card)
    let b := c e₀
    have hall_b : ∀ e ∈ inducedEdges G S, c e = b := fun e he => hmono e he e₀ he₀
    have hScard_le : S.card ≤ 5 := by
      have := Finset.card_le_univ S
      simpa using this
    have hScard_ge : 3 ≤ S.card := by
      by_contra hlt
      have hle := card_inducedEdges_le_choose_two G S
      have hch : Nat.choose S.card 2 ≤ 1 := (Nat.choose_le_choose 2 (by omega : S.card ≤ 2)).trans (by decide)
      omega
    have hScard_ne3 : S.card ≠ 3 := by
      intro h3
      have htop : (inducedEdges (⊤ : SimpleGraph (Fin 5)) S).card = 3 := by
        rw [card_inducedEdges_top, h3]; decide
      have heq_top : inducedEdges G S = inducedEdges (⊤ : SimpleGraph (Fin 5)) S :=
        Finset.eq_of_subset_of_card_le (inducedEdges_subset_top G S) (by omega)
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := htri S h3
      rw [← heq_top] at he₁ he₂
      exact hne ((hall_b e₁ he₁).trans (hall_b e₂ he₂).symm)
    have hScard_ne5 : S.card ≠ 5 := by
      intro h5
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h5)
      rw [hSuniv, inducedEdges_univ] at hall_b
      have hsub : G.edgeFinset ⊆ k5Edges.filter (fun e => c e = b) := by
        intro e he
        refine Finset.mem_filter.mpr ⟨?_, hall_b e he⟩
        rw [← top_fin5_edgeFinset_eq]
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
          exact G.ne_of_adj (by simpa [SimpleGraph.mem_edgeFinset] using he)
      have hc := Finset.card_le_card hsub
      rw [hcnt b] at hc
      omega
    have hS4 : S.card = 4 := by omega
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS4]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcompl
    have hSv : S = Finset.univ.erase v := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx hxv
        subst hxv
        have hv_in : x ∈ Finset.univ \ S := hv_eq ▸ Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hv_in).2 hx
      · intro hxv
        by_contra hxS
        have hx_in : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        rw [hv_eq, Finset.mem_singleton] at hx_in
        exact hxv hx_in
    refine ⟨v, b, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      have he' := Finset.mem_filter.mp he
      have he_ind_erase : e ∈ inducedEdges (⊤ : SimpleGraph (Fin 5)) (Finset.univ.erase v) := by
        rw [inducedEdges_top_erase_eq]
        exact he'.1
      have he_top := inducedEdges_mono (⊤ : SimpleGraph (Fin 5)) (Finset.subset_univ _) he_ind_erase
      refine Finset.mem_sdiff.mpr ⟨he_top, ?_⟩
      intro he_G
      have he_GS : e ∈ inducedEdges G S := by
        rw [hSv, mem_inducedEdges_iff]
        exact ⟨((mem_inducedEdges_iff G Finset.univ e).mp he_G).1,
          ((mem_inducedEdges_iff (⊤ : SimpleGraph (Fin 5)) (Finset.univ.erase v) e).mp he_ind_erase).2⟩
      have hcb := hall_b e he_GS
      rw [hcb] at he'
      cases b <;> simp at he'
    · rw [hbad v b]
      exact hmiss_le
  by_cases h1 : ∀ S : Finset (Fin 5), 3 ≤ (inducedEdges G S).card →
      ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c5Color1 x ≠ c5Color1 y
  · exact ⟨c5Color1, h1⟩
  · by_cases h2 : ∀ S : Finset (Fin 5), 3 ≤ (inducedEdges G S).card →
        ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c5Color2 x ≠ c5Color2 y
    · exact ⟨c5Color2, h2⟩
    · obtain ⟨v₁, b₁, heq1⟩ := hfail_imp c5Color1 (fun T hT => (c5_no_mono_tri T hT).1)
        c5_color_counts.1 c5_bad_card.1 h1
      obtain ⟨v₂, b₂, heq2⟩ := hfail_imp c5Color2 (fun T hT => (c5_no_mono_tri T hT).2)
        c5_color_counts.2 c5_bad_card.2 h2
      exact (c5_bad_disjoint v₁ v₂ b₁ b₂ (heq1.trans heq2.symm)).elim

/-! ### Part 6: Dense-case good-triple bound for `m ∈ {4, 5, 6}` -/

private lemma card_F_bound_of_bad_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Finset (Sym2 V))) (gMin : ℕ)
    (hsrc : ∀ E ∈ F, ∃ S, E = inducedEdges G S)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1)
    (hbad : (F.filter (fun E => (goodTriples G (vertsOf E)).card < gMin)).card ≤ 1) :
    gMin * (F.card - 1) ≤ Nat.choose (Fintype.card V) 3 := by
  let Fgood := F.filter (fun E => gMin ≤ (goodTriples G (vertsOf E)).card)
  let Fbad := F.filter (fun E => (goodTriples G (vertsOf E)).card < gMin)
  have hFsplit : Fgood.card + Fbad.card = F.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F)
      (p := fun E => gMin ≤ (goodTriples G (vertsOf E)).card)
    have hrew : F.filter (fun E => ¬ gMin ≤ (goodTriples G (vertsOf E)).card) = Fbad := by
      ext E
      simp [Fbad]
    rw [← hrew]
    exact h
  have hdisj : (Fgood : Set (Finset (Sym2 V))).PairwiseDisjoint (fun E => goodTriples G (vertsOf E)) := by
    intro E hE D hD hED
    have hEF := (Finset.mem_filter.mp (Finset.mem_coe.mp hE)).1
    have hDF := (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).1
    obtain ⟨SE, hSE⟩ := hsrc E hEF
    obtain ⟨SD, hSD⟩ := hsrc D hDF
    apply disjoint_goodTriples G
    rw [inducedEdges_vertsOf G hSE, inducedEdges_vertsOf G hSD]
    exact hlin E hEF D hDF hED
  have hbi_sub : Fgood.biUnion (fun E => goodTriples G (vertsOf E)) ⊆
      (Finset.univ : Finset V).powersetCard 3 := by
    intro T hT
    obtain ⟨E, _, hTE⟩ := Finset.mem_biUnion.mp hT
    have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTE).1).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT3⟩
  have hsum : Fgood.card * gMin ≤ Nat.choose (Fintype.card V) 3 := by
    calc
      Fgood.card * gMin
          = ∑ _E ∈ Fgood, gMin := by simp
      _ ≤ ∑ E ∈ Fgood, (goodTriples G (vertsOf E)).card :=
            Finset.sum_le_sum (fun E hE => (Finset.mem_filter.mp hE).2)
      _ = (Fgood.biUnion (fun E => goodTriples G (vertsOf E))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset V).powersetCard 3).card := Finset.card_le_card hbi_sub
      _ = Nat.choose (Fintype.card V) 3 := by rw [Finset.card_powersetCard, Finset.card_univ]
  have hFbad : Fbad.card ≤ 1 := hbad
  have hFgood_ge : F.card - 1 ≤ Fgood.card := by omega
  calc
    gMin * (F.card - 1) = (F.card - 1) * gMin := mul_comm _ _
    _ ≤ Fgood.card * gMin := Nat.mul_le_mul_right gMin hFgood_ge
    _ ≤ Nat.choose (Fintype.card V) 3 := hsum

private lemma bad_pair_contradiction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₁ U₂ : Finset V} {u₀ m M rMin gMin : ℕ}
    (hU1 : U₁.card = u₀) (hU2 : U₂.card = u₀) (hne : U₁ ≠ U₂)
    (he1 : m ≤ (inducedEdges G U₁).card)
    (hlin : (inducedEdges G U₁ ∩ inducedEdges G U₂).card ≤ 1)
    (hmissU : (missingEdges G Finset.univ).card ≤ M)
    (hr1 : rMin ≤ (missingEdges G U₁).card)
    (hr2 : rMin ≤ (missingEdges G U₂).card)
    (hinter_force : Nat.choose (u₀ - 2) 2 < 2 * rMin - M)
    (hg_force : gMin ≤ Nat.choose (m - 1) 2)
    (hm_ge : 2 ≤ m) (hu0_ge : 3 ≤ u₀) :
    gMin ≤ (goodTriples G U₁).card := by
  have hmiss_inter : 2 * rMin - M ≤ (missingEdges G (U₁ ∩ U₂)).card := by
    have h1 := Finset.card_union_add_card_inter (missingEdges G U₁) (missingEdges G U₂)
    have h2 : (missingEdges G U₁ ∪ missingEdges G U₂).card ≤ M :=
      (Finset.card_le_card (Finset.union_subset (missingEdges_subset_univ G U₁)
        (missingEdges_subset_univ G U₂))).trans hmissU
    have h3 : (missingEdges G U₁ ∩ missingEdges G U₂).card ≤ (missingEdges G (U₁ ∩ U₂)).card :=
      Finset.card_le_card (missingEdges_inter G U₁ U₂)
    omega
  have hinter_card_ge : u₀ - 1 ≤ (U₁ ∩ U₂).card := by
    by_contra hlt
    have hle : (U₁ ∩ U₂).card ≤ u₀ - 2 := by omega
    have hch := Nat.choose_le_choose 2 hle
    have hmc := card_inducedEdges_add_missingEdges G (U₁ ∩ U₂)
    omega
  have hinter_card_le : (U₁ ∩ U₂).card ≤ u₀ - 1 := by
    by_contra hgt
    have hle1 : (U₁ ∩ U₂).card ≤ U₁.card := Finset.card_le_card Finset.inter_subset_left
    have heq1 : U₁ ∩ U₂ = U₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : U₁ ∩ U₂ = U₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  have hinter_eq : (U₁ ∩ U₂).card = u₀ - 1 := le_antisymm hinter_card_le hinter_card_ge
  have hsdiff : (U₁ \ (U₁ ∩ U₂)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hU1, hinter_eq]
    omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hx_mem : x ∈ U₁ \ (U₁ ∩ U₂) := hx_eq ▸ Finset.mem_singleton_self x
  have hxU1 : x ∈ U₁ := (Finset.mem_sdiff.mp hx_mem).1
  have hxnot : x ∉ U₁ ∩ U₂ := (Finset.mem_sdiff.mp hx_mem).2
  have hU1_eq : U₁ = insert x (U₁ ∩ U₂) := by
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hzU1
      by_cases hzI : z ∈ U₁ ∩ U₂
      · exact Or.inr hzI
      · left
        have hz_in : z ∈ U₁ \ (U₁ ∩ U₂) := Finset.mem_sdiff.mpr ⟨hzU1, hzI⟩
        rw [hx_eq, Finset.mem_singleton] at hz_in
        exact hz_in
    · rintro (rfl | hzI)
      · exact hxU1
      · exact Finset.inter_subset_left hzI
  have hinc_ge : m - 1 ≤ ((inducedEdges G U₁).filter (fun e => x ∈ e)).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := inducedEdges G U₁) (fun e => x ∈ e)
    have hnotx_sub : (inducedEdges G U₁).filter (fun e => x ∉ e) ⊆ inducedEdges G (U₁ ∩ U₂) := by
      intro e he_m
      have h1 := Finset.mem_filter.mp he_m
      have h2 := Finset.mem_filter.mp h1.1
      refine Finset.mem_filter.mpr ⟨h2.1, fun z hz => ?_⟩
      have hzU1 : z ∈ U₁ := h2.2 z hz
      rw [hU1_eq] at hzU1
      rcases Finset.mem_insert.mp hzU1 with rfl | hzI
      · exact (h1.2 hz).elim
      · exact hzI
    have hnotx_le : ((inducedEdges G U₁).filter (fun e => x ∉ e)).card ≤ 1 := by
      have hc := Finset.card_le_card hnotx_sub
      rw [inducedEdges_inter] at hc
      exact hc.trans hlin
    omega
  have hdeg_eq : (U₁.filter (fun y => G.Adj x y)).card =
      ((inducedEdges G U₁).filter (fun e => x ∈ e)).card :=
    card_adj_eq_card_incident G hxU1
  have hdeg_ge : m - 1 ≤ (U₁.filter (fun y => G.Adj x y)).card := by omega
  exact hg_force.trans ((Nat.choose_le_choose 2 hdeg_ge).trans (goodTriples_ge_of_star G hxU1))

private lemma vertsOf_card_lt_univ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Finset (Sym2 V))) {E : Finset (Sym2 V)} (hEF : E ∈ F)
    (hsrc : ∀ D ∈ F, ∃ S, D = inducedEdges G S)
    (hanti : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hsupp : ∀ A ∈ F, ∀ e ∈ A, ∃ B ∈ F, B ≠ A ∧ A ∩ B = {e})
    (hEne : E.Nonempty) :
    (vertsOf E).card < Fintype.card V := by
  by_contra hge
  have hcard : (vertsOf E).card = Fintype.card V := le_antisymm (Finset.card_le_univ _) (by omega)
  have huniv : vertsOf E = Finset.univ := Finset.eq_univ_of_card _ hcard
  obtain ⟨S, hSE⟩ := hsrc E hEF
  have hEeq : E = G.edgeFinset := by
    rw [← inducedEdges_vertsOf G hSE, huniv, inducedEdges_univ]
  obtain ⟨e, heE⟩ := hEne
  obtain ⟨D, hDF, hDE, _⟩ := hsupp E hEF e heE
  obtain ⟨SD, hSD⟩ := hsrc D hDF
  have hDsub : D ⊆ E := by
    rw [hEeq, hSD]
    exact inducedEdges_subset_edgeFinset G SD
  exact hDE (hanti D hDF E hEF hDsub)

private lemma vertsOf_ne_of_ne {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {E₁ E₂ : Finset (Sym2 V)} {S₁ S₂ : Finset V}
    (h1 : E₁ = inducedEdges G S₁) (h2 : E₂ = inducedEdges G S₂) (hne : E₁ ≠ E₂) :
    vertsOf E₁ ≠ vertsOf E₂ := by
  intro heq
  apply hne
  rw [← inducedEdges_vertsOf G h1, ← inducedEdges_vertsOf G h2, heq]

/-! ### Part 7: Assembly of all `m ≥ 2` -/

theorem main_solution : OMA.R_mo_330734_R1.H1 := by
  intro m hm G _ hGmin F hFne hvalid hanti hsupp hlin
  have hsubG : ∀ E ∈ F, E ⊆ G.edgeFinset := by
    intro E hEF
    obtain ⟨_, S, rfl⟩ := hvalid E hEF
    exact inducedEdges_subset_edgeFinset G S
  have hsize : ∀ E ∈ F, m ≤ E.card := fun E hEF => (hvalid E hEF).1
  have hsrc : ∀ E ∈ F, ∃ S, E = inducedEdges G S := fun E hEF => (hvalid E hEF).2
  have hNle : G.edgeFinset.card ≤ (2 * m - 1) * (m - 1) := by
    have h := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at h
    have hch : Nat.choose (2 * m - 1) 2 = (2 * m - 1) * (m - 1) := by
      rw [Nat.choose_two_right]
      have hsub : 2 * m - 1 - 1 = 2 * (m - 1) := by omega
      rw [hsub]
      have hmul : (2 * m - 1) * (2 * (m - 1)) = 2 * ((2 * m - 1) * (m - 1)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    omega
  by_cases hm2 : m = 2
  · subst hm2
    obtain ⟨E, hEF⟩ := hFne
    obtain ⟨hE2, S, hSE⟩ := hvalid E hEF
    have hUlt := vertsOf_card_lt_univ G F hEF hsrc hanti hsupp (Finset.card_pos.mp (by omega))
    rw [Fintype.card_fin] at hUlt
    have hUle2 : (vertsOf E).card ≤ 2 := by omega
    have hEle := card_inducedEdges_le_choose_two G (vertsOf E)
    rw [inducedEdges_vertsOf G hSE] at hEle
    have hch : Nat.choose (vertsOf E).card 2 ≤ 1 :=
      (Nat.choose_le_choose 2 hUle2).trans (by decide)
    omega
  by_cases hm7 : 7 ≤ m
  · apply two_colorable_of_pairs_lt hm F hsize hlin
    have hp := pairs_le_edge_deg_bound hm G.edgeFinset F hsubG hsize hlin
    have hd_lt : (G.edgeFinset.card - 1) / (m - 1) < 2 * m - 1 := by
      apply Nat.div_lt_of_lt_mul
      have hpos : 0 < (2 * m - 1) * (m - 1) := Nat.mul_pos (by omega) (by omega)
      have hcomm : (m - 1) * (2 * m - 1) = (2 * m - 1) * (m - 1) := mul_comm _ _
      omega
    have hd_le : (G.edgeFinset.card - 1) / (m - 1) ≤ 2 * m - 2 := by omega
    have h1 : G.edgeFinset.card * ((G.edgeFinset.card - 1) / (m - 1)) *
        (((G.edgeFinset.card - 1) / (m - 1)) - 1) ≤
        ((2 * m - 1) * (m - 1)) * (2 * m - 2) * (2 * m - 3) := by
      have hmul1 := Nat.mul_le_mul hNle hd_le
      have hmul2 := Nat.mul_le_mul hmul1 (Nat.sub_le_sub_right hd_le 1)
      have hsub3 : 2 * m - 2 - 1 = 2 * m - 3 := by omega
      rwa [hsub3] at hmul2
    have h2 : ((2 * m - 1) * (m - 1)) * (2 * m - 2) * (2 * m - 3) <
        (2 * m - 1) * Nat.choose (2 * m - 2) (m - 1) := by
      have hcb := central_binom_ineq (m - 1) (by omega)
      have hrew1 : 2 * (m - 1) = 2 * m - 2 := by omega
      have hrew2 : 2 * m - 2 - 1 = 2 * m - 3 := by omega
      rw [hrew1, hrew2] at hcb
      have hassoc : ((2 * m - 1) * (m - 1)) * (2 * m - 2) * (2 * m - 3) =
          (2 * m - 1) * ((m - 1) * (2 * m - 2) * (2 * m - 3)) := by ring
      rw [hassoc]
      exact Nat.mul_lt_mul_of_pos_left hcb (by omega)
    exact lt_of_le_of_lt (hp.trans h1) h2
  by_cases hm3 : m = 3
  · subst hm3
    by_cases hN6 : G.edgeFinset.card ≤ 6
    · apply two_colorable_of_pairs_lt (by decide : 2 ≤ 3) F hsize hlin
      have hp := pairs_le_edge_deg_bound (by decide : 2 ≤ 3) G.edgeFinset F hsubG hsize hlin
      have hd : (G.edgeFinset.card - 1) / (3 - 1) ≤ 2 := by omega
      have hden : (2 * 3 - 1) * Nat.choose (2 * 3 - 2) (3 - 1) = 30 := by decide
      rw [hden]
      have hmul1 : G.edgeFinset.card * ((G.edgeFinset.card - 1) / (3 - 1)) ≤ 6 * 2 :=
        Nat.mul_le_mul hN6 hd
      have hmul2 : G.edgeFinset.card * ((G.edgeFinset.card - 1) / (3 - 1)) *
          (((G.edgeFinset.card - 1) / (3 - 1)) - 1) ≤ 6 * 2 * 1 :=
        Nat.mul_le_mul hmul1 (by omega)
      omega
    · obtain ⟨c, hc⟩ := exists_good_c5_coloring G (by omega)
      refine ⟨c, fun E hEF => ?_⟩
      obtain ⟨hE3, S, rfl⟩ := hvalid E hEF
      exact hc S hE3
  by_cases hm4 : m = 4
  · subst hm4
    apply two_colorable_of_pairs_lt (by decide : 2 ≤ 4) F hsize hlin
    have hden : (2 * 4 - 1) * Nat.choose (2 * 4 - 2) (4 - 1) = 140 := by decide
    rw [hden]
    by_cases hN12 : G.edgeFinset.card ≤ 12
    · have hp := pairs_le_edge_deg_bound (by decide : 2 ≤ 4) G.edgeFinset F hsubG hsize hlin
      have hd : (G.edgeFinset.card - 1) / (4 - 1) ≤ 3 := by omega
      have hmul1 := Nat.mul_le_mul hN12 hd
      have hmul2 := Nat.mul_le_mul hmul1 (show ((G.edgeFinset.card - 1) / (4 - 1)) - 1 ≤ 2 by omega)
      omega
    · have hM8 : (missingEdges G Finset.univ).card ≤ 8 := by
        have hm' := card_inducedEdges_add_missingEdges G Finset.univ
        rw [inducedEdges_univ, Finset.card_univ, Fintype.card_fin] at hm'
        have hch : Nat.choose 7 2 = 21 := by decide
        rw [hch] at hm'
        omega
      have hbad_char : ∀ E ∈ F, (goodTriples G (vertsOf E)).card < 3 →
          (vertsOf E).card = 5 ∧ 6 ≤ (missingEdges G (vertsOf E)).card := by
        intro E hEF hglt
        obtain ⟨hE4, S, hSE⟩ := hvalid E hEF
        have hUe : (inducedEdges G (vertsOf E)).card = E.card := by rw [inducedEdges_vertsOf G hSE]
        have hUlt := vertsOf_card_lt_univ G F hEF hsrc hanti hsupp (Finset.card_pos.mp (by omega))
        rw [Fintype.card_fin] at hUlt
        have hUge4 : 4 ≤ (vertsOf E).card := by
          by_contra hlt
          have hle := card_inducedEdges_le_choose_two G (vertsOf E)
          have hch : Nat.choose (vertsOf E).card 2 ≤ 3 :=
            (Nat.choose_le_choose 2 (by omega : (vertsOf E).card ≤ 3)).trans (by decide)
          omega
        have hU_ne4 : (vertsOf E).card ≠ 4 := by
          intro h4
          have hg := (goodTriples_u4 G h4 (by omega)).1
          omega
        have hU_ne6 : (vertsOf E).card ≠ 6 := by
          intro h6
          have hmissE : (missingEdges G (vertsOf E)).card ≤ 8 :=
            (Finset.card_le_card (missingEdges_subset_univ G _)).trans hM8
          have hm6 := card_inducedEdges_add_missingEdges G (vertsOf E)
          rw [h6] at hm6
          have hch62 : Nat.choose 6 2 = 15 := by decide
          rw [hch62] at hm6
          have hlin6 := goodTriples_linear_bound G (vertsOf E)
          rw [h6] at hlin6
          have hch63 : Nat.choose 6 3 = 20 := by decide
          rw [hch63] at hlin6
          omega
        have hU5 : (vertsOf E).card = 5 := by omega
        have hE_lt5 : (inducedEdges G (vertsOf E)).card < 5 := by
          by_contra hge5
          have hg := goodTriples_u5_e5 G hU5 (by omega)
          omega
        have hm5 := card_inducedEdges_add_missingEdges G (vertsOf E)
        rw [hU5] at hm5
        have hch52 : Nat.choose 5 2 = 10 := by decide
        rw [hch52] at hm5
        exact ⟨hU5, by omega⟩
      have hbad1 : (F.filter (fun E => (goodTriples G (vertsOf E)).card < 3)).card ≤ 1 := by
        by_contra hgt
        obtain ⟨E₁, hE₁, E₂, hE₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (F.filter (fun E => (goodTriples G (vertsOf E)).card < 3)).card)
        have hE1F := (Finset.mem_filter.mp hE₁).1
        have hE2F := (Finset.mem_filter.mp hE₂).1
        have hg1 := (Finset.mem_filter.mp hE₁).2
        have hg2 := (Finset.mem_filter.mp hE₂).2
        obtain ⟨hU1, hr1⟩ := hbad_char E₁ hE1F hg1
        obtain ⟨hU2, hr2⟩ := hbad_char E₂ hE2F hg2
        obtain ⟨S₁, hS1⟩ := hsrc E₁ hE1F
        obtain ⟨S₂, hS2⟩ := hsrc E₂ hE2F
        have hUne := vertsOf_ne_of_ne G hS1 hS2 hne
        have hg_ge := bad_pair_contradiction G (u₀ := 5) (m := 4) (M := 8) (rMin := 6) (gMin := 3)
          hU1 hU2 hUne (by rw [inducedEdges_vertsOf G hS1]; exact hsize E₁ hE1F)
          (by rw [inducedEdges_vertsOf G hS1, inducedEdges_vertsOf G hS2]; exact hlin E₁ hE1F E₂ hE2F hne)
          hM8 hr1 hr2 (by decide) (by decide) (by decide) (by decide)
        omega
      have hFcard := card_F_bound_of_bad_le_one G F 3 hsrc hlin hbad1
      rw [Fintype.card_fin] at hFcard
      have hch73 : Nat.choose 7 3 = 35 := by decide
      rw [hch73] at hFcard
      have hFle : F.card ≤ 12 := by omega
      have hp := pairs_le_card_mul_pred F
      have hmul : F.card * (F.card - 1) ≤ 12 * 11 := Nat.mul_le_mul hFle (by omega)
      omega
  by_cases hm5 : m = 5
  · subst hm5
    apply two_colorable_of_pairs_lt (by decide : 2 ≤ 5) F hsize hlin
    have hden : (2 * 5 - 1) * Nat.choose (2 * 5 - 2) (5 - 1) = 630 := by decide
    rw [hden]
    by_cases hN24 : G.edgeFinset.card ≤ 24
    · have hp := pairs_le_edge_deg_bound (by decide : 2 ≤ 5) G.edgeFinset F hsubG hsize hlin
      have hd : (G.edgeFinset.card - 1) / (5 - 1) ≤ 5 := by omega
      have hmul1 := Nat.mul_le_mul hN24 hd
      have hmul2 := Nat.mul_le_mul hmul1 (show ((G.edgeFinset.card - 1) / (5 - 1)) - 1 ≤ 4 by omega)
      omega
    · have hM11 : (missingEdges G Finset.univ).card ≤ 11 := by
        have hm' := card_inducedEdges_add_missingEdges G Finset.univ
        rw [inducedEdges_univ, Finset.card_univ, Fintype.card_fin] at hm'
        have hch : Nat.choose 9 2 = 36 := by decide
        rw [hch] at hm'
        omega
      have hbad_char : ∀ E ∈ F, (goodTriples G (vertsOf E)).card < 4 →
          (vertsOf E).card = 6 ∧ 9 ≤ (missingEdges G (vertsOf E)).card := by
        intro E hEF hglt
        obtain ⟨hE5, S, hSE⟩ := hvalid E hEF
        have hUe : (inducedEdges G (vertsOf E)).card = E.card := by rw [inducedEdges_vertsOf G hSE]
        have hUlt := vertsOf_card_lt_univ G F hEF hsrc hanti hsupp (Finset.card_pos.mp (by omega))
        rw [Fintype.card_fin] at hUlt
        have hUge4 : 4 ≤ (vertsOf E).card := by
          by_contra hlt
          have hle := card_inducedEdges_le_choose_two G (vertsOf E)
          have hch : Nat.choose (vertsOf E).card 2 ≤ 3 :=
            (Nat.choose_le_choose 2 (by omega : (vertsOf E).card ≤ 3)).trans (by decide)
          omega
        have hU_ne4 : (vertsOf E).card ≠ 4 := by
          intro h4
          have hg := (goodTriples_u4 G h4 (by omega)).2 (by omega)
          omega
        have hU_ne5 : (vertsOf E).card ≠ 5 := by
          intro h5
          have hg := goodTriples_u5_e5 G h5 (by omega)
          omega
        have hU_ne7 : (vertsOf E).card ≠ 7 := by
          intro h7
          have hmissE : (missingEdges G (vertsOf E)).card ≤ 11 :=
            (Finset.card_le_card (missingEdges_subset_univ G _)).trans hM11
          have hm7 := card_inducedEdges_add_missingEdges G (vertsOf E)
          rw [h7] at hm7
          have hch72 : Nat.choose 7 2 = 21 := by decide
          rw [hch72] at hm7
          have hlin7 := goodTriples_linear_bound G (vertsOf E)
          rw [h7] at hlin7
          have hch73 : Nat.choose 7 3 = 35 := by decide
          rw [hch73] at hlin7
          omega
        have hU_ne8 : (vertsOf E).card ≠ 8 := by
          intro h8
          have hmissE : (missingEdges G (vertsOf E)).card ≤ 11 :=
            (Finset.card_le_card (missingEdges_subset_univ G _)).trans hM11
          have hm8 := card_inducedEdges_add_missingEdges G (vertsOf E)
          rw [h8] at hm8
          have hch82 : Nat.choose 8 2 = 28 := by decide
          rw [hch82] at hm8
          have hlin8 := goodTriples_linear_bound G (vertsOf E)
          rw [h8] at hlin8
          have hch83 : Nat.choose 8 3 = 56 := by decide
          rw [hch83] at hlin8
          omega
        have hU6 : (vertsOf E).card = 6 := by omega
        have hE_lt7 : (inducedEdges G (vertsOf E)).card < 7 := by
          by_contra hge7
          have hlin6 := goodTriples_linear_bound G (vertsOf E)
          rw [hU6] at hlin6
          have hch63 : Nat.choose 6 3 = 20 := by decide
          rw [hch63] at hlin6
          omega
        have hm6 := card_inducedEdges_add_missingEdges G (vertsOf E)
        rw [hU6] at hm6
        have hch62 : Nat.choose 6 2 = 15 := by decide
        rw [hch62] at hm6
        exact ⟨hU6, by omega⟩
      have hbad1 : (F.filter (fun E => (goodTriples G (vertsOf E)).card < 4)).card ≤ 1 := by
        by_contra hgt
        obtain ⟨E₁, hE₁, E₂, hE₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (F.filter (fun E => (goodTriples G (vertsOf E)).card < 4)).card)
        have hE1F := (Finset.mem_filter.mp hE₁).1
        have hE2F := (Finset.mem_filter.mp hE₂).1
        have hg1 := (Finset.mem_filter.mp hE₁).2
        have hg2 := (Finset.mem_filter.mp hE₂).2
        obtain ⟨hU1, hr1⟩ := hbad_char E₁ hE1F hg1
        obtain ⟨hU2, hr2⟩ := hbad_char E₂ hE2F hg2
        obtain ⟨S₁, hS1⟩ := hsrc E₁ hE1F
        obtain ⟨S₂, hS2⟩ := hsrc E₂ hE2F
        have hUne := vertsOf_ne_of_ne G hS1 hS2 hne
        have hg_ge := bad_pair_contradiction G (u₀ := 6) (m := 5) (M := 11) (rMin := 9) (gMin := 4)
          hU1 hU2 hUne (by rw [inducedEdges_vertsOf G hS1]; exact hsize E₁ hE1F)
          (by rw [inducedEdges_vertsOf G hS1, inducedEdges_vertsOf G hS2]; exact hlin E₁ hE1F E₂ hE2F hne)
          hM11 hr1 hr2 (by decide) (by decide) (by decide) (by decide)
        omega
      have hFcard := card_F_bound_of_bad_le_one G F 4 hsrc hlin hbad1
      rw [Fintype.card_fin] at hFcard
      have hch93 : Nat.choose 9 3 = 84 := by decide
      rw [hch93] at hFcard
      have hFle : F.card ≤ 22 := by omega
      have hp := pairs_le_card_mul_pred F
      have hmul : F.card * (F.card - 1) ≤ 22 * 21 := Nat.mul_le_mul hFle (by omega)
      omega
  · have hm6 : m = 6 := by omega
    subst hm6
    apply two_colorable_of_pairs_lt (by decide : 2 ≤ 6) F hsize hlin
    have hden : (2 * 6 - 1) * Nat.choose (2 * 6 - 2) (6 - 1) = 2772 := by decide
    rw [hden]
    by_cases hN45 : G.edgeFinset.card ≤ 45
    · have hp := pairs_le_edge_deg_bound (by decide : 2 ≤ 6) G.edgeFinset F hsubG hsize hlin
      have hd : (G.edgeFinset.card - 1) / (6 - 1) ≤ 8 := by omega
      have hmul1 := Nat.mul_le_mul hN45 hd
      have hmul2 := Nat.mul_le_mul hmul1 (show ((G.edgeFinset.card - 1) / (6 - 1)) - 1 ≤ 7 by omega)
      omega
    · have hM9 : (missingEdges G Finset.univ).card ≤ 9 := by
        have hm' := card_inducedEdges_add_missingEdges G Finset.univ
        rw [inducedEdges_univ, Finset.card_univ, Fintype.card_fin] at hm'
        have hch : Nat.choose 11 2 = 55 := by decide
        rw [hch] at hm'
        omega
      have hbad_char : ∀ E ∈ F, (goodTriples G (vertsOf E)).card < 4 →
          (vertsOf E).card = 6 ∧ 9 ≤ (missingEdges G (vertsOf E)).card := by
        intro E hEF hglt
        obtain ⟨hE6, S, hSE⟩ := hvalid E hEF
        have hUe : (inducedEdges G (vertsOf E)).card = E.card := by rw [inducedEdges_vertsOf G hSE]
        have hUlt := vertsOf_card_lt_univ G F hEF hsrc hanti hsupp (Finset.card_pos.mp (by omega))
        rw [Fintype.card_fin] at hUlt
        have hUge4 : 4 ≤ (vertsOf E).card := by
          by_contra hlt
          have hle := card_inducedEdges_le_choose_two G (vertsOf E)
          have hch : Nat.choose (vertsOf E).card 2 ≤ 3 :=
            (Nat.choose_le_choose 2 (by omega : (vertsOf E).card ≤ 3)).trans (by decide)
          omega
        have hU_ne4 : (vertsOf E).card ≠ 4 := by
          intro h4
          have hg := (goodTriples_u4 G h4 (by omega)).2 (by omega)
          omega
        have hU_ne5 : (vertsOf E).card ≠ 5 := by
          intro h5
          have hlin5 := goodTriples_linear_bound G (vertsOf E)
          rw [h5] at hlin5
          have hch53 : Nat.choose 5 3 = 10 := by decide
          rw [hch53] at hlin5
          omega
        have hU_le6 : (vertsOf E).card ≤ 6 := by
          by_contra hge7
          have hmissE : (missingEdges G (vertsOf E)).card ≤ 9 :=
            (Finset.card_le_card (missingEdges_subset_univ G _)).trans hM9
          have hmu := card_inducedEdges_add_missingEdges G (vertsOf E)
          have hlinu := goodTriples_linear_bound G (vertsOf E)
          have hcases : (vertsOf E).card = 7 ∨ (vertsOf E).card = 8 ∨
              (vertsOf E).card = 9 ∨ (vertsOf E).card = 10 := by omega
          rcases hcases with h7 | h8 | h9 | h10
          · rw [h7] at hmu hlinu
            have h1 : Nat.choose 7 2 = 21 := by decide
            have h2 : Nat.choose 7 3 = 35 := by decide
            rw [h1] at hmu; rw [h2] at hlinu
            omega
          · rw [h8] at hmu hlinu
            have h1 : Nat.choose 8 2 = 28 := by decide
            have h2 : Nat.choose 8 3 = 56 := by decide
            rw [h1] at hmu; rw [h2] at hlinu
            omega
          · rw [h9] at hmu hlinu
            have h1 : Nat.choose 9 2 = 36 := by decide
            have h2 : Nat.choose 9 3 = 84 := by decide
            rw [h1] at hmu; rw [h2] at hlinu
            omega
          · rw [h10] at hmu hlinu
            have h1 : Nat.choose 10 2 = 45 := by decide
            have h2 : Nat.choose 10 3 = 120 := by decide
            rw [h1] at hmu; rw [h2] at hlinu
            omega
        have hU6 : (vertsOf E).card = 6 := by omega
        have hE_lt7 : (inducedEdges G (vertsOf E)).card < 7 := by
          by_contra hge7
          have hlin6 := goodTriples_linear_bound G (vertsOf E)
          rw [hU6] at hlin6
          have hch63 : Nat.choose 6 3 = 20 := by decide
          rw [hch63] at hlin6
          omega
        have hm6 := card_inducedEdges_add_missingEdges G (vertsOf E)
        rw [hU6] at hm6
        have hch62 : Nat.choose 6 2 = 15 := by decide
        rw [hch62] at hm6
        exact ⟨hU6, by omega⟩
      have hbad1 : (F.filter (fun E => (goodTriples G (vertsOf E)).card < 4)).card ≤ 1 := by
        by_contra hgt
        obtain ⟨E₁, hE₁, E₂, hE₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (F.filter (fun E => (goodTriples G (vertsOf E)).card < 4)).card)
        have hE1F := (Finset.mem_filter.mp hE₁).1
        have hE2F := (Finset.mem_filter.mp hE₂).1
        have hg1 := (Finset.mem_filter.mp hE₁).2
        have hg2 := (Finset.mem_filter.mp hE₂).2
        obtain ⟨hU1, hr1⟩ := hbad_char E₁ hE1F hg1
        obtain ⟨hU2, hr2⟩ := hbad_char E₂ hE2F hg2
        obtain ⟨S₁, hS1⟩ := hsrc E₁ hE1F
        obtain ⟨S₂, hS2⟩ := hsrc E₂ hE2F
        have hUne := vertsOf_ne_of_ne G hS1 hS2 hne
        have hg_ge := bad_pair_contradiction G (u₀ := 6) (m := 6) (M := 9) (rMin := 9) (gMin := 4)
          hU1 hU2 hUne (by rw [inducedEdges_vertsOf G hS1]; exact hsize E₁ hE1F)
          (by rw [inducedEdges_vertsOf G hS1, inducedEdges_vertsOf G hS2]; exact hlin E₁ hE1F E₂ hE2F hne)
          hM9 hr1 hr2 (by decide) (by decide) (by decide) (by decide)
        omega
      have hFcard := card_F_bound_of_bad_le_one G F 4 hsrc hlin hbad1
      rw [Fintype.card_fin] at hFcard
      have hch113 : Nat.choose 11 3 = 165 := by decide
      rw [hch113] at hFcard
      have hFle : F.card ≤ 42 := by omega
      have hp := pairs_le_card_mul_pred F
      have hmul : F.card * (F.card - 1) ≤ 42 * 41 := Nat.mul_le_mul hFle (by omega)
      omega

end OMA.MO330734R1H1

theorem OMA.solution : OMA.R_mo_330734_R1.H1 := OMA.MO330734R1H1.main_solution
