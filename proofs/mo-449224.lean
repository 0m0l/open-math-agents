import OMAStatements.S_mo_449224

/-
Copyright 2026 The Open Math Agents Authors.
Released under Apache 2.0 license as described in the file LICENSE.
The ordered-monomial action is from the Open Math Agents proof of mo-387041.
-/

namespace OMA.P_mo_449224

open OMA.S_mo_449224
open scoped LieAlgebra TensorProduct

section BirkhoffWitt

private noncomputable def actRec {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    ℕ → ι → Multiset ι → (Multiset ι →₀ k)
  | 0, i, _ => Finsupp.single {i} 1
  | m + 1, i, M =>
    if hM : M = 0 then Finsupp.single {i} 1
    else
      let j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      let M' := M.erase j
      if i ≤ j then Finsupp.single (i ::ₘ M) 1
      else
        let v := actRec b m i M'
        let rem := v - Finsupp.single (i ::ₘ M') 1
        Finsupp.single (i ::ₘ M) 1 +
          Finsupp.linearCombination k (actRec b m j) rem +
          Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆)

private lemma min_mem_multiset {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0) :
    M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM) ∈ M :=
  Multiset.mem_toFinset.mp (Finset.min'_mem M.toFinset (Multiset.toFinset_nonempty.mpr hM))

private lemma min_le_erase {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0) :
    let j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
    ∀ x ∈ M.erase j, j ≤ x := by
  intro j x hx
  exact Finset.min'_le M.toFinset x (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hx))

private lemma erase_min_card_le {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0)
    {m : ℕ} (hm : M.card ≤ m + 1) :
    (M.erase (M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM))).card ≤ m := by
  rw [Multiset.card_erase_of_mem (min_mem_multiset hM), Nat.pred_eq_sub_one]
  have hpos : 0 < M.card := Multiset.card_pos.mpr hM
  omega

private lemma linearCombination_support_card_le {k ι α : Type*} [Field k] [DecidableEq ι]
    (f : α → (Multiset ι →₀ k)) (l : α →₀ k) {d : ℕ}
    (hf : ∀ a ∈ l.support, ∀ N ∈ (f a).support, N.card ≤ d) :
    ∀ N ∈ (Finsupp.linearCombination k f l).support, N.card ≤ d := by
  intro N hN
  rw [Finsupp.linearCombination_apply] at hN
  have hsum := Finsupp.support_sum (f := l) (g := fun a c => c • f a) hN
  rw [Finset.mem_biUnion] at hsum
  obtain ⟨a, ha, haN⟩ := hsum
  exact hf a ha N (Finsupp.support_smul haN)

private lemma actRec_card_bounds {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    ∀ (m : ℕ) (i : ι) (M : Multiset ι), M.card ≤ m →
      (∀ N ∈ (actRec b m i M).support, N.card ≤ M.card + 1) ∧
      (∀ N ∈ (actRec b m i M - Finsupp.single (i ::ₘ M) 1).support, N.card ≤ M.card) := by
  intro m
  induction m with
  | zero =>
    intro i M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    have hzero : actRec b 0 i 0 = Finsupp.single (i ::ₘ 0) 1 := by
      simp [actRec, Multiset.cons_zero]
    rw [hzero, sub_self]
    refine ⟨?_, by simp⟩
    intro N hN
    have hN' := Finsupp.support_single_subset hN
    rw [Finset.mem_singleton] at hN'
    subst hN'
    simp
  | succ m ih =>
    intro i M hm
    by_cases hM : M = 0
    · subst hM
      have hzero : actRec b (m + 1) i 0 = Finsupp.single (i ::ₘ 0) 1 := by
        simp [actRec, Multiset.cons_zero]
      rw [hzero, sub_self]
      refine ⟨?_, by simp⟩
      intro N hN
      have hN' := Finsupp.support_single_subset hN
      rw [Finset.mem_singleton] at hN'
      subst hN'
      simp
    · set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      set M' := M.erase j
      have hM'card : M'.card ≤ m := erase_min_card_le hM hm
      have hM'succ : M'.card + 1 = M.card := by
        rw [Multiset.card_erase_of_mem (min_mem_multiset hM), Nat.pred_eq_sub_one]
        have hpos : 0 < M.card := Multiset.card_pos.mpr hM
        omega
      by_cases hij : i ≤ j
      · have hact : actRec b (m + 1) i M = Finsupp.single (i ::ₘ M) 1 := by
          simp [actRec, hM, j, hij]
        rw [hact, sub_self]
        refine ⟨?_, by simp⟩
        intro N hN
        have hN' := Finsupp.support_single_subset hN
        rw [Finset.mem_singleton] at hN'
        subst hN'
        simp
      · have hact : actRec b (m + 1) i M =
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b m j)
                (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          simp [actRec, hM, j, M', hij]
        set rem := actRec b m i M' - Finsupp.single (i ::ₘ M') 1
        have hrem_card : ∀ N ∈ rem.support, N.card ≤ M'.card := (ih i M' hM'card).2
        have hterm1 : ∀ N ∈ (Finsupp.linearCombination k (actRec b m j) rem).support,
            N.card ≤ M.card := by
          apply linearCombination_support_card_le
          intro N₁ hN₁ N₂ hN₂
          have h1 : N₁.card ≤ m := (hrem_card N₁ hN₁).trans hM'card
          have h2 := (ih j N₁ h1).1 N₂ hN₂
          have h3 := hrem_card N₁ hN₁
          omega
        have hterm2 : ∀ N ∈ (Finsupp.linearCombination k (fun r => actRec b m r M')
            (b.repr ⁅b i, b j⁆)).support, N.card ≤ M.card := by
          apply linearCombination_support_card_le
          intro r _ N hN
          have h2 := (ih r M' hM'card).1 N hN
          omega
        have hsub : actRec b (m + 1) i M - Finsupp.single (i ::ₘ M) 1 =
            Finsupp.linearCombination k (actRec b m j) rem +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          rw [hact]
          abel
        refine ⟨?_, ?_⟩
        · rw [hact]
          intro N hN
          rcases Finset.mem_union.mp (Finsupp.support_add hN) with hN1 | hN2
          · rcases Finset.mem_union.mp (Finsupp.support_add hN1) with hNs | hNt1
            · have hN' := Finsupp.support_single_subset hNs
              rw [Finset.mem_singleton] at hN'
              subst hN'
              simp
            · exact (hterm1 N hNt1).trans (Nat.le_succ _)
          · exact (hterm2 N hN2).trans (Nat.le_succ _)
        · rw [hsub]
          intro N hN
          rcases Finset.mem_union.mp (Finsupp.support_add hN) with hN1 | hN2
          · exact hterm1 N hN1
          · exact hterm2 N hN2

private lemma actRec_succ_eq {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    ∀ (m : ℕ) (i : ι) (M : Multiset ι), M.card ≤ m →
      actRec b (m + 1) i M = actRec b m i M := by
  intro m
  induction m with
  | zero =>
    intro i M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    simp [actRec]
  | succ m ih =>
    intro i M hm
    by_cases hM : M = 0
    · subst hM
      simp [actRec]
    · set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      set M' := M.erase j
      have hM'card : M'.card ≤ m := erase_min_card_le hM hm
      by_cases hij : i ≤ j
      · simp [actRec, hM, j, hij]
      · have hv : actRec b (m + 1) i M' = actRec b m i M' := ih i M' hM'card
        have hrem_card : ∀ N ∈ (actRec b m i M' - Finsupp.single (i ::ₘ M') 1).support,
            N.card ≤ m := fun N hN => ((actRec_card_bounds b m i M' hM'card).2 N hN).trans hM'card
        have hlin1 : Finsupp.linearCombination k (actRec b (m + 1) j)
              (actRec b (m + 1) i M' - Finsupp.single (i ::ₘ M') 1) =
            Finsupp.linearCombination k (actRec b m j)
              (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) := by
          rw [hv]
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl ?_
          intro N hN
          rw [ih j N (hrem_card N hN)]
        have hlin2 : Finsupp.linearCombination k (fun r => actRec b (m + 1) r M')
              (b.repr ⁅b i, b j⁆) =
            Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [ih r M' hM'card]
        simp only [actRec, dif_neg hM]
        change (if i ≤ j then Finsupp.single (i ::ₘ M) 1 else
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b (m + 1) j)
                (actRec b (m + 1) i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b (m + 1) r M') (b.repr ⁅b i, b j⁆)) =
          (if i ≤ j then Finsupp.single (i ::ₘ M) 1 else
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b m j)
                (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆))
        rw [if_neg hij, if_neg hij, hlin1, hlin2]

private lemma actRec_eq_of_le {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : ι)
    (M : Multiset ι) (hcard : M.card ≤ m₁) :
    actRec b m₂ i M = actRec b m₁ i M := by
  induction hle with
  | refl => rfl
  | @step n hn ih =>
    rw [actRec_succ_eq b n i M (hcard.trans hn), ih]

private noncomputable def act {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i : ι) (M : Multiset ι) : Multiset ι →₀ k :=
  actRec b M.card i M

private lemma actRec_eq_act {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) {m : ℕ} (i : ι) (M : Multiset ι)
    (hcard : M.card ≤ m) :
    actRec b m i M = act b i M :=
  actRec_eq_of_le b hcard i M le_rfl

private noncomputable def bwRep {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    L →ₗ[k] Module.End k (Multiset ι →₀ k) :=
  b.constr k fun i => Finsupp.linearCombination k (act b i)

private lemma bwRep_basis_single {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i : ι) (M : Multiset ι) :
    bwRep b (b i) (Finsupp.single M 1) = act b i M := by
  simp [bwRep, Module.Basis.constr_basis, Finsupp.linearCombination_single]

private lemma bwRep_single_eq_linearCombination {k L ι : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [LinearOrder ι] (b : Module.Basis ι k L) (x : L) (M : Multiset ι) :
    bwRep b x (Finsupp.single M 1) =
      Finsupp.linearCombination k (fun r => act b r M) (b.repr x) := by
  have h : (LinearMap.applyₗ (Finsupp.single M 1)).comp (bwRep b) =
      (Finsupp.linearCombination k (fun r => act b r M)).comp b.repr.toLinearMap := by
    apply b.ext
    intro i
    simp [bwRep_basis_single]
  exact LinearMap.congr_fun h x

private lemma act_zero {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i : ι) :
    act b i 0 = Finsupp.single {i} 1 := by
  simp [act, actRec]

private lemma act_card_bounds {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i : ι) (M : Multiset ι) :
    (∀ N ∈ (act b i M).support, N.card ≤ M.card + 1) ∧
    (∀ N ∈ (act b i M - Finsupp.single (i ::ₘ M) 1).support, N.card ≤ M.card) :=
  actRec_card_bounds b M.card i M le_rfl

private lemma act_of_le_all {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i : ι) (M : Multiset ι)
    (hle : ∀ x ∈ M, i ≤ x) :
    act b i M = Finsupp.single (i ::ₘ M) 1 := by
  by_cases hM : M = 0
  · subst hM
    exact act_zero b i
  · have hcard : ∃ m, M.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (mt Multiset.card_eq_zero.mp hM)
    obtain ⟨m, hm⟩ := hcard
    have hact : act b i M = actRec b (m + 1) i M := by simp [act, hm]
    have hij : i ≤ M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM) := by
      apply Finset.le_min'
      intro y hy
      exact hle y (Multiset.mem_toFinset.mp hy)
    rw [hact]
    simp [actRec, hM, hij]

private lemma min'_cons_of_le {ι : Type*} [LinearOrder ι] (j : ι) (M' : Multiset ι)
    (hj : ∀ x ∈ M', j ≤ x) :
    (j ::ₘ M').toFinset.min' (Multiset.toFinset_nonempty.mpr Multiset.cons_ne_zero) = j := by
  apply le_antisymm
  · exact Finset.min'_le _ j (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self j M'))
  · refine Finset.le_min' _ _ _ fun y hy => ?_
    rw [Multiset.mem_toFinset, Multiset.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact le_rfl
    · exact hj y hy'

private lemma act_cons_of_lt {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) {j i : ι} {M' : Multiset ι}
    (hj : ∀ x ∈ M', j ≤ x) (hji : j < i) :
    act b i (j ::ₘ M') =
      Finsupp.single (i ::ₘ j ::ₘ M') 1 +
        bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) +
        bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
  have hne : j ::ₘ M' ≠ 0 := Multiset.cons_ne_zero
  have hmin : (j ::ₘ M').toFinset.min' (Multiset.toFinset_nonempty.mpr hne) = j :=
    min'_cons_of_le j M' hj
  have herase : (j ::ₘ M').erase j = M' := Multiset.erase_cons_head j M'
  have hcard : (j ::ₘ M').card = M'.card + 1 := Multiset.card_cons j M'
  have hact_def : act b i (j ::ₘ M') = actRec b (M'.card + 1) i (j ::ₘ M') := by
    simp [act, hcard]
  rw [hact_def]
  simp only [actRec, dif_neg hne, hmin, herase, if_neg (not_le_of_gt hji)]
  have hrem_card : ∀ N ∈ (actRec b M'.card i M' - Finsupp.single (i ::ₘ M') 1).support,
      N.card ≤ M'.card := (act_card_bounds b i M').2
  have h1 : Finsupp.linearCombination k (actRec b M'.card j)
        (actRec b M'.card i M' - Finsupp.single (i ::ₘ M') 1) =
      bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
    change Finsupp.linearCombination k (actRec b M'.card j)
        (act b i M' - Finsupp.single (i ::ₘ M') 1) =
      bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1)
    rw [bwRep, Module.Basis.constr_basis]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl ?_
    intro N hN
    rw [actRec_eq_act b j N (hrem_card N hN)]
  have h2 : Finsupp.linearCombination k (fun r => actRec b M'.card r M') (b.repr ⁅b i, b j⁆) =
      bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
    rw [bwRep_single_eq_linearCombination]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [actRec_eq_act b r M' le_rfl]
  rw [h1, h2]

private lemma bwRep_min_comm_basis {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (i j : ι) (M' : Multiset ι)
    (hj : ∀ x ∈ M', j ≤ x) :
    bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) -
      bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
      bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hM' : act b i M' = Finsupp.single (i ::ₘ M') 1 := by
      apply act_of_le_all
      intro x hx
      exact hij.le.trans (hj x hx)
    have hj_M' : ∀ x ∈ M', i ≤ x := fun x hx => hij.le.trans (hj x hx)
    have hi_comm := act_cons_of_lt b hj_M' hij
    have hact_j : act b j (i ::ₘ M') =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) +
          bwRep b ⁅b j, b i⁆ (Finsupp.single M' 1) := hi_comm
    have hact_i : act b i M' = Finsupp.single (i ::ₘ M') 1 := hM'
    have hrem : act b j M' = Finsupp.single (j ::ₘ M') 1 + (act b j M' - Finsupp.single (j ::ₘ M') 1) := by
      abel
    have hbj : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
        bwRep b (b i) (Finsupp.single (j ::ₘ M') 1) +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) := by
      rw [bwRep_basis_single]
      nth_rw 1 [hrem]
      rw [map_add]
    have hj_all : ∀ x ∈ j ::ₘ M', i ≤ x := fun x hx => by
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hij.le
      · exact hij.le.trans (hj x hx')
    have hbi_jM' : bwRep b (b i) (Finsupp.single (j ::ₘ M') 1) =
        Finsupp.single (i ::ₘ j ::ₘ M') 1 := by
      rw [bwRep_basis_single, act_of_le_all b i (j ::ₘ M') hj_all]
    have hbj_iM' : bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) +
          bwRep b ⁅b j, b i⁆ (Finsupp.single M' 1) := by
      rw [bwRep_basis_single, hact_i, bwRep_basis_single, hact_j]
    have hswap : i ::ₘ j ::ₘ M' = j ::ₘ i ::ₘ M' := Multiset.cons_swap i j M'
    rw [hbj, hbi_jM', hbj_iM', hswap, ← lie_skew (b i) (b j), map_neg, LinearMap.neg_apply]
    abel
  · simp
  · have hbj : bwRep b (b j) (Finsupp.single M' 1) = Finsupp.single (j ::ₘ M') 1 := by
      rw [bwRep_basis_single, act_of_le_all b j M' hj]
    have hj_all : ∀ x ∈ i ::ₘ M', j ≤ x := fun x hx => by
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hji.le
      · exact hj x hx'
    have hrem : act b i M' = Finsupp.single (i ::ₘ M') 1 + (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
      abel
    have h1 : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
        Finsupp.single (i ::ₘ j ::ₘ M') 1 +
          bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) +
          bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
      rw [hbj, bwRep_basis_single, act_cons_of_lt b hj hji]
    have h2 : bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
      rw [bwRep_basis_single]
      nth_rw 1 [hrem]
      rw [map_add, bwRep_basis_single, act_of_le_all b j (i ::ₘ M') hj_all]
    have hswap : i ::ₘ j ::ₘ M' = j ::ₘ i ::ₘ M' := Multiset.cons_swap i j M'
    rw [h1, h2, hswap]
    abel

private lemma bwRep_comm_extend_left {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (y : L) (v : Multiset ι →₀ k)
    (h : ∀ r : ι, bwRep b (b r) (bwRep b y v) - bwRep b y (bwRep b (b r) v) =
      bwRep b ⁅b r, y⁆ v)
    (x : L) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  let f1 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b z (bwRep b y v) - bwRep b y (bwRep b z v)
      map_add' := fun z₁ z₂ => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c z => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  let f2 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b ⁅z, y⁆ v
      map_add' := fun z₁ z₂ => by
        simp only [add_lie, map_add, LinearMap.add_apply]
      map_smul' := fun c z => by
        simp only [smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have heq : f1 = f2 := b.ext h
  exact LinearMap.congr_fun heq x

private lemma bwRep_comm_extend_right {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (x : L) (v : Multiset ι →₀ k)
    (h : ∀ r : ι, bwRep b x (bwRep b (b r) v) - bwRep b (b r) (bwRep b x v) =
      bwRep b ⁅x, b r⁆ v)
    (y : L) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  let f1 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b x (bwRep b z v) - bwRep b z (bwRep b x v)
      map_add' := fun z₁ z₂ => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c z => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  let f2 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b ⁅x, z⁆ v
      map_add' := fun z₁ z₂ => by
        simp only [lie_add, map_add, LinearMap.add_apply]
      map_smul' := fun c z => by
        simp only [lie_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have heq : f1 = f2 := b.ext h
  exact LinearMap.congr_fun heq y

private lemma bwRep_comm_extend_vec {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (x y : L) (v : Multiset ι →₀ k)
    (h : ∀ M ∈ v.support,
      bwRep b x (bwRep b y (Finsupp.single M 1)) -
        bwRep b y (bwRep b x (Finsupp.single M 1)) =
      bwRep b ⁅x, y⁆ (Finsupp.single M 1)) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  have hv2 : v = Finsupp.linearCombination k (fun M => Finsupp.single M 1) v := by
    simp only [Finsupp.linearCombination_apply]
    conv_lhs => rw [← Finsupp.sum_single v]
    refine Finset.sum_congr rfl ?_
    intro M _
    simp [Finsupp.smul_single]
  rw [hv2, Finsupp.linearCombination_apply]
  simp only [map_finsuppSum, map_smul]
  rw [← Finsupp.sum_sub]
  refine Finset.sum_congr rfl ?_
  intro M hM
  dsimp only
  rw [← smul_sub, h M hM]

private lemma bwRep_min_comm_right {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (x : L) (j : ι) (M' : Multiset ι)
    (hj : ∀ y ∈ M', j ≤ y) :
    bwRep b x (bwRep b (b j) (Finsupp.single M' 1)) -
      bwRep b (b j) (bwRep b x (Finsupp.single M' 1)) =
      bwRep b ⁅x, b j⁆ (Finsupp.single M' 1) :=
  bwRep_comm_extend_left b (b j) (Finsupp.single M' 1)
    (fun r => bwRep_min_comm_basis b r j M' hj) x

private lemma bwRep_basis_comm_le {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    ∀ (m : ℕ) (i k_idx : ι) (M : Multiset ι), M.card ≤ m →
      bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M 1)) -
        bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M 1)) =
        bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M 1) := by
  intro m
  induction m with
  | zero =>
    intro i k_idx M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    exact bwRep_min_comm_basis b i k_idx 0 (by simp)
  | succ m ih =>
    have ih_xy : ∀ (x y : L) (M : Multiset ι), M.card ≤ m →
        bwRep b x (bwRep b y (Finsupp.single M 1)) -
          bwRep b y (bwRep b x (Finsupp.single M 1)) =
          bwRep b ⁅x, y⁆ (Finsupp.single M 1) := fun x y M hm =>
      bwRep_comm_extend_left b y (Finsupp.single M 1)
        (fun i => bwRep_comm_extend_right b (b i) (Finsupp.single M 1)
          (fun r => ih i r M hm) y) x
    have ih_vec : ∀ (x y : L) (v : Multiset ι →₀ k),
        (∀ N ∈ v.support, N.card ≤ m) →
        bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v :=
      fun x y v hv => bwRep_comm_extend_vec b x y v (fun N hN => ih_xy x y N (hv N hN))
    have h_lt : ∀ (i k_idx : ι) (M : Multiset ι), M.card ≤ m + 1 → k_idx < i →
        bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M 1)) -
          bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M 1)) =
          bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M 1) := by
      intro i k_idx M hm hki
      by_cases hm0 : M.card ≤ m
      · exact ih i k_idx M hm0
      · have hne : M ≠ 0 := by
          intro h0
          subst h0
          simp at hm0
        set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hne)
        set M' := M.erase j
        have hM_eq : M = j ::ₘ M' := (Multiset.cons_erase (min_mem_multiset hne)).symm
        have hM'card : M'.card ≤ m := erase_min_card_le hne hm
        have hj : ∀ x ∈ M', j ≤ x := min_le_erase hne
        by_cases hkj : k_idx ≤ j
        · have hMall : ∀ x ∈ M, k_idx ≤ x := by
            intro x hx
            rw [hM_eq, Multiset.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hkj
            · exact hkj.trans (hj x hx')
          exact bwRep_min_comm_basis b i k_idx M hMall
        · have hjk : j < k_idx := lt_of_not_ge hkj
          have hji : j < i := hjk.trans hki
          have hM_single : Finsupp.single M 1 = bwRep b (b j) (Finsupp.single M' 1) := by
            rw [bwRep_basis_single, act_of_le_all b j M' hj, ← hM_eq]
          have h_step_comm : ∀ (u : ι), j < u →
              bwRep b (b u) (bwRep b (b j) (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b u) (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1))) +
                bwRep b ⁅b u, b j⁆ (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1)) := by
            intro u _
            set w : ι := if u = i then k_idx else i
            have hrem_split : bwRep b (b w) (Finsupp.single M' 1) =
                Finsupp.single (w ::ₘ M') 1 + (act b w M' - Finsupp.single (w ::ₘ M') 1) := by
              rw [bwRep_basis_single]
              abel
            have h_rem_card : ∀ N ∈ (act b w M' - Finsupp.single (w ::ₘ M') 1).support,
                N.card ≤ m := fun N hN => ((act_card_bounds b w M').2 N hN).trans hM'card
            have h_j_wM' : ∀ x ∈ w ::ₘ M', j ≤ x := by
              intro x hx
              rw [Multiset.mem_cons] at hx
              rcases hx with rfl | hx'
              · by_cases hui : u = i
                · subst hui; simp [w, hjk.le]
                · simp [w, hui, hji.le]
              · exact hj x hx'
            have h1 := bwRep_min_comm_basis b u j (w ::ₘ M') h_j_wM'
            have h2 := ih_vec (b u) (b j) (act b w M' - Finsupp.single (w ::ₘ M') 1) h_rem_card
            rw [hrem_split, map_add, map_add, map_add, map_add, map_add]
            rw [eq_add_of_sub_eq h1, eq_add_of_sub_eq h2]
            abel
          have hstep_ik :
              bwRep b (b i) (bwRep b (b j) (bwRep b (b k_idx) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) +
                bwRep b ⁅b i, b j⁆ (bwRep b (b k_idx) (Finsupp.single M' 1)) := by
            have h := h_step_comm i hji
            simpa [hki.ne'] using h
          have hstep_ki :
              bwRep b (b k_idx) (bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) := by
            have h := h_step_comm k_idx hjk
            simpa [hki.ne] using h
          have hkj_comm := bwRep_min_comm_basis b k_idx j M' hj
          have hij_comm := bwRep_min_comm_basis b i j M' hj
          have h_ik_M' : bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1)) -
              bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1)) =
              bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1) := ih i k_idx M' hM'card
          have h_ij_k : bwRep b ⁅b i, b j⁆ (bwRep b (b k_idx) (Finsupp.single M' 1)) -
              bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1)) =
              bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) :=
            ih_xy ⁅b i, b j⁆ (b k_idx) M' hM'card
          have h_i_kj : bwRep b (b i) (bwRep b ⁅b k_idx, b j⁆ (Finsupp.single M' 1)) -
              bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) =
              bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) :=
            ih_xy (b i) ⁅b k_idx, b j⁆ M' hM'card
          have h_j_ik := bwRep_min_comm_right b ⁅b i, b k_idx⁆ j M' hj
          have hjac : ⁅⁅b i, b j⁆, b k_idx⁆ + ⁅b i, ⁅b k_idx, b j⁆⁆ + ⁅b j, ⁅b i, b k_idx⁆⁆ = 0 := by
            have hl := lie_jacobi (b i) (b j) (b k_idx)
            rw [← lie_skew ⁅b i, b j⁆ (b k_idx), ← lie_skew (b k_idx) (b j), lie_neg,
              ← lie_skew (b i) (b k_idx), lie_neg]
            calc -⁅b k_idx, ⁅b i, b j⁆⁆ + -⁅b i, ⁅b j, b k_idx⁆⁆ + -⁅b j, ⁅b k_idx, b i⁆⁆
                = -(⁅b i, ⁅b j, b k_idx⁆⁆ + ⁅b j, ⁅b k_idx, b i⁆⁆ + ⁅b k_idx, ⁅b i, b j⁆⁆) := by abel
              _ = -0 := by rw [hl]
              _ = 0 := neg_zero
          have hjac_rep :
              bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) = 0 := by
            rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, hjac, map_zero,
              LinearMap.zero_apply]
          rw [hM_single]
          have h_bk : bwRep b (b k_idx) (bwRep b (b j) (Finsupp.single M' 1)) =
              bwRep b (b j) (bwRep b (b k_idx) (Finsupp.single M' 1)) +
              bwRep b ⁅b k_idx, b j⁆ (Finsupp.single M' 1) :=
            (eq_add_of_sub_eq hkj_comm).trans (add_comm _ _)
          have h_bi : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
              bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) +
              bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) :=
            (eq_add_of_sub_eq hij_comm).trans (add_comm _ _)
          rw [h_bk, h_bi, map_add, map_add, hstep_ik, hstep_ki]
          have h_j_diff :
              bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) -
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) := by
            rw [← map_sub, h_ik_M']
          have h_j_ik_eq :
              bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) =
                bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) := by
            have h1 : bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) -
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) =
                -bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) := by
              rw [h_j_ik, ← lie_skew (b j) ⁅b i, b k_idx⁆, map_neg, LinearMap.neg_apply, neg_neg]
            have h2 := congrArg Neg.neg h1
            simp only [neg_sub, neg_neg] at h2
            exact (eq_add_of_sub_eq h2).trans (add_comm _ _)
          have h_j_i_k :
              bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) := by
            rw [← map_add, eq_add_of_sub_eq h_ik_M', add_comm]
          rw [h_j_i_k, h_j_ik_eq]
          have h_ij_k' := eq_add_of_sub_eq h_ij_k
          have h_i_kj' := eq_add_of_sub_eq h_i_kj
          rw [h_ij_k', h_i_kj']
          have h_goal :
              (bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                (bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                  bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1)) +
                (bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                  bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1))) +
                (bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                  bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)))) -
              (bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) +
                bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1))) =
              bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) := by
            calc _ = bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                    (bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                      bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                      bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1)) := by abel
              _ = _ := by rw [hjac_rep, add_zero]
          exact h_goal
    intro i k_idx M hm
    rcases lt_trichotomy k_idx i with hki | rfl | hik
    · exact h_lt i k_idx M hm hki
    · simp
    · have h := h_lt k_idx i M hm hik
      rw [← lie_skew (b i) (b k_idx), map_neg, LinearMap.neg_apply, ← h, neg_sub]

private lemma bwRep_comm {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (x y : L) (v : Multiset ι →₀ k) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  apply bwRep_comm_extend_vec b x y v
  intro M _
  apply bwRep_comm_extend_left b y (Finsupp.single M 1)
  intro i
  apply bwRep_comm_extend_right b (b i) (Finsupp.single M 1)
  intro r
  exact bwRep_basis_comm_le b M.card i r M le_rfl

end BirkhoffWitt

noncomputable section

private abbrev SL := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private lemma trace_zero (x : SL) : x.val 0 0 + x.val 1 1 = 0 := by
  have hx : Matrix.trace x.val = 0 := x.property
  simpa [Matrix.trace, Fin.sum_univ_two] using hx

private def coords : SL ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace (!![v 0, v 1; v 2, -v 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl
  left_inv x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> try rfl
    change -x.val 0 0 = x.val 1 1
    linear_combination -(trace_zero x)
  right_inv v := by funext i; fin_cases i <;> rfl

private def slBasis : Module.Basis (Fin 3) ℂ SL := Module.Basis.ofEquivFun coords

private def h : SL := coords.symm ![1, 0, 0]
private def e : SL := coords.symm ![0, 1, 0]
private def f : SL := coords.symm ![0, 0, 1]

private lemma coords_h (x : SL) :
    coords ⁅h, x⁆ = ![0, 2 * coords x 1, -2 * coords x 2] := by
  change ![⁅h, x⁆.val 0 0, ⁅h, x⁆.val 0 1, ⁅h, x⁆.val 1 0] = _
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  funext i
  fin_cases i <;>
    simp [h, coords, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma coords_e (x : SL) :
    coords ⁅e, x⁆ = ![coords x 2, -2 * coords x 0, 0] := by
  have hx : x.val 1 1 = -x.val 0 0 := by linear_combination trace_zero x
  change ![⁅e, x⁆.val 0 0, ⁅e, x⁆.val 0 1, ⁅e, x⁆.val 1 0] = _
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  funext i
  fin_cases i <;>
    simp [e, coords, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx] <;>
    ring

private lemma coords_f (x : SL) :
    coords ⁅f, x⁆ = ![-coords x 1, 0, 2 * coords x 0] := by
  have hx : x.val 1 1 = -x.val 0 0 := by linear_combination trace_zero x
  change ![⁅f, x⁆.val 0 0, ⁅f, x⁆.val 0 1, ⁅f, x⁆.val 1 0] = _
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  funext i
  fin_cases i <;>
    simp [f, coords, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx] <;>
    ring

private lemma slSimple : LieAlgebra.IsSimple ℂ SL := by
  classical
  refine ⟨?_, LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℂ (by decide)⟩
  intro J
  by_cases hj : J = ⊥
  · exact Or.inl hj
  right
  obtain ⟨x, hxJ, hx⟩ := J.toSubmodule.ne_bot_iff.mp
    (show J.toSubmodule ≠ ⊥ from fun hz => hj (by
      ext y
      change y ∈ J.toSubmodule ↔ y ∈ (⊥ : Submodule ℂ SL)
      rw [hz]))
  have hmem : h ∈ J := by
    have cancel (c : ℂ) (y : SL) (hc : c ≠ 0) (hy : y ∈ J)
        (heq : coords y = ![c, 0, 0]) : h ∈ J := by
      have heqy : y = c • h := by
        apply coords.injective
        rw [heq, map_smul, h, LinearEquiv.apply_symm_apply]
        funext i
        fin_cases i <;> simp
      rw [heqy] at hy
      simpa [smul_smul, inv_mul_cancel₀ hc] using J.smul_mem c⁻¹ hy
    by_cases h1 : coords x 1 = 0
    · by_cases h2 : coords x 2 = 0
      · refine cancel (coords x 0) x ?_ hxJ ?_
        · intro h0
          apply hx
          apply coords.injective
          rw [map_zero]
          funext i
          fin_cases i <;> assumption
        · funext i
          fin_cases i <;> simp_all
      · apply cancel (-2 * coords x 2) ⁅e, ⁅h, x⁆⁆ (by exact mul_ne_zero (by norm_num) h2)
          (J.lie_mem (J.lie_mem hxJ))
        simp [coords_e, coords_h]
    · apply cancel (-(2 * coords x 1)) ⁅f, ⁅h, x⁆⁆ (by exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) h1))
        (J.lie_mem (J.lie_mem hxJ))
      simp [coords_f, coords_h]
  have emem : e ∈ J := by
    have hh : ⁅e, h⁆ ∈ J := J.lie_mem hmem
    have heq : ⁅e, h⁆ = (-2 : ℂ) • e := by
      apply coords.injective
      rw [coords_e, map_smul]
      simp only [h, e, LinearEquiv.apply_symm_apply]
      funext i
      fin_cases i <;> norm_num <;> rfl
    rw [heq] at hh
    simpa [smul_smul, show (-2 : ℂ)⁻¹ * (-2 : ℂ) = 1 by norm_num] using
      J.smul_mem ((-2 : ℂ)⁻¹) hh
  have fmem : f ∈ J := by
    have hh : ⁅f, h⁆ ∈ J := J.lie_mem hmem
    have heq : ⁅f, h⁆ = (2 : ℂ) • f := by
      apply coords.injective
      rw [coords_f, map_smul]
      simp only [h, f, LinearEquiv.apply_symm_apply]
      funext i
      fin_cases i <;> norm_num <;> rfl
    rw [heq] at hh
    simpa [smul_smul, show (2 : ℂ)⁻¹ * (2 : ℂ) = 1 by norm_num] using
      J.smul_mem ((2 : ℂ)⁻¹) hh
  apply eq_top_iff.mpr
  intro y _
  have hy : y = coords y 0 • h + coords y 1 • e + coords y 2 • f := by
    apply coords.injective
    simp only [map_add, map_smul, h, e, f, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp
  rw [hy]
  exact J.add_mem (J.add_mem (J.smul_mem _ hmem) (J.smul_mem _ emem)) (J.smul_mem _ fmem)

private abbrev Loop := LieAlgebra.loopAlgebra ℂ ℤ SL
private abbrev Idx := ℤ ×ₗ Fin 3
private def idx (n : ℤ) (i : Fin 3) : Idx := toLex (n, i)
private def deg (i : Idx) : ℤ := (ofLex i).1

private def loopBasis : Module.Basis Idx ℂ Loop :=
  ((Finsupp.basis fun _ : ℤ => slBasis).map
    (LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ SL).symm).reindex
    ((Equiv.sigmaEquivProd ℤ (Fin 3)).trans (toLex : ℤ × Fin 3 ≃ Idx))

private def current (n : ℤ) : SL →ₗ[ℂ] Loop :=
  TensorProduct.mk ℂ _ _ (AddMonoidAlgebra.single n 1)

private lemma current_apply (n : ℤ) (x : SL) :
    current n x = AddMonoidAlgebra.single n 1 ⊗ₜ[ℂ] x := rfl

private lemma loopBasis_apply (i : Idx) :
    loopBasis i = current (deg i) (slBasis (ofLex i).2) := by
  rw [loopBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, Finsupp.coe_basis]
  exact LieAlgebra.LoopAlgebra.toFinsupp_symm_single ℂ ℤ SL (deg i) (slBasis (ofLex i).2)

private lemma current_bracket (m n : ℤ) (x y : SL) :
    ⁅current m x, current n y⁆ = current (m + n) ⁅x, y⁆ := by
  simp only [current_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    AddMonoidAlgebra.single_mul_single, mul_one]

private lemma repr_current (m : ℤ) (x : SL) (i : Idx) (hi : deg i ≠ m) :
    loopBasis.repr (current m x) i = 0 := by
  have heq : current m x = ∑ j : Fin 3, slBasis.repr x j • loopBasis (idx m j) := by
    simp only [loopBasis_apply, idx, deg, ofLex_toLex]
    simp only [← map_smul, ← map_sum, slBasis.sum_repr]
  rw [heq, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hj : idx m j ≠ i := fun he => hi (by simpa [idx, deg] using (congrArg deg he).symm)
  simp [Module.Basis.repr_self_apply, hj]

private lemma bracket_support (i j l : Idx)
    (hl : l ∈ (loopBasis.repr ⁅loopBasis i, loopBasis j⁆).support) :
    deg l = deg i + deg j := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hl
  rw [loopBasis_apply i, loopBasis_apply j, current_bracket]
  exact repr_current _ _ _ hn

private lemma linearCombination_support_card_le_aux {α β : Type} (g : α → β →₀ ℂ)
    (c : α →₀ ℂ) (q : β)
    (hq : q ∈ (Finsupp.linearCombination ℂ g c).support) :
    ∃ a ∈ c.support, q ∈ (g a).support := by
  classical
  rw [Finsupp.linearCombination_apply] at hq
  obtain ⟨a, ha, haq⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hq)
  exact ⟨a, ha, Finsupp.support_smul haq⟩


private abbrev Raw := Multiset Idx
private abbrev RawSpace := Raw →₀ ℂ

private def good (P : Raw) : Prop := ∀ i ∈ P, deg i < 0
private def wt (P : Raw) : ℤ := -(P.map deg).sum

private lemma good_zero : good 0 := by simp [good]

private lemma good_cons (i : Idx) (P : Raw) :
    good (i ::ₘ P) ↔ deg i < 0 ∧ good P := by
  simp only [good, Multiset.mem_cons, or_imp, forall_and, forall_eq]

private lemma wt_zero : wt 0 = 0 := by simp [wt]

private lemma wt_cons (i : Idx) (P : Raw) :
    wt (i ::ₘ P) = wt P - deg i := by simp [wt]; ring

private lemma least_deg {i j : Idx} (hij : i ≤ j) : deg i ≤ deg j :=
  Prod.Lex.monotone_fst_ofLex hij

set_option maxRecDepth 4096 in
private lemma act_support (i : Idx) (P Q : Raw) (hq : Q ∈ (act loopBasis i P).support) :
    wt Q = wt P - deg i ∧ (good Q → good P) ∧ Q ≠ 0 := by
  suffices H : ∀ k (P : Raw), P.card = k → ∀ (i : Idx) (Q : Raw),
      Q ∈ (act loopBasis i P).support →
      wt Q = wt P - deg i ∧ (good Q → good P) ∧ Q ≠ 0 by
    exact H _ P rfl i Q hq
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P hk i Q hq
    have singletonCase (hq' : Q ∈ (Finsupp.single (i ::ₘ P) (1 : ℂ)).support) :
        wt Q = wt P - deg i ∧ (good Q → good P) ∧ Q ≠ 0 := by
      have heq : Q = i ::ₘ P := Finset.mem_singleton.mp (Finsupp.support_single_subset hq')
      subst Q
      exact ⟨wt_cons _ _, fun hg => (good_cons _ _).mp hg |>.2, Multiset.cons_ne_zero⟩
    by_cases hil : ∀ j ∈ P, i ≤ j
    · rw [act_of_le_all loopBasis i P hil] at hq
      exact singletonCase hq
    · have hp : P ≠ 0 := fun hp => hil (by simp [hp])
      let j := P.toFinset.min' (Multiset.toFinset_nonempty.mpr hp)
      let T := P.erase j
      have hP : j ::ₘ T = P := Multiset.cons_erase (min_mem_multiset hp)
      have hj : ∀ l ∈ T, j ≤ l := min_le_erase hp
      have hji : j < i := by
        push Not at hil
        obtain ⟨l, hl, hli⟩ := hil
        exact (Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hl)).trans_lt hli
      have hT : T.card < k := by
        have hc := congrArg Multiset.card hP
        simp only [Multiset.card_cons, hk] at hc
        omega
      rw [← hP, act_cons_of_lt loopBasis hj hji, hP] at hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq' | hq'
      · rcases Finset.mem_union.mp (Finsupp.support_add hq') with hq' | hq'
        · exact singletonCase hq'
        · rw [bwRep, Module.Basis.constr_basis] at hq'
          obtain ⟨N, hN, hQN⟩ :=
            linearCombination_support_card_le_aux _ _ _ hq'
          have hncard := (act_card_bounds loopBasis i T).2 N hN
          obtain ⟨hwtQ, hgoodQ, hneQ⟩ := ih _ (hncard.trans_lt hT) N rfl j Q hQN
          have hwtN : wt N = wt T - deg i := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hN) with hn | hn
            · exact (ih _ hT T rfl i N hn).1
            · have heq : N = i ::ₘ T := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
              rw [heq, wt_cons]
          refine ⟨by rw [← hP, wt_cons]; omega, ?_, hneQ⟩
          intro hg
          have hgt : good T := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hN) with hn | hn
            · exact (ih _ hT T rfl i N hn).2.1 (hgoodQ hg)
            · have heq : N = i ::ₘ T := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
              exact (good_cons _ _).mp (heq ▸ hgoodQ hg) |>.2
          have hne : T ≠ 0 := by
            intro he
            simpa [he, act_zero] using hN
          obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hne
          rw [← hP, good_cons]
          exact ⟨(least_deg (hj l hl)).trans_lt (hgt l hl), hgt⟩
      · rw [bwRep_single_eq_linearCombination] at hq'
        obtain ⟨l, hl, hQl⟩ := linearCombination_support_card_le_aux _ _ _ hq'
        obtain ⟨hwtQ, hgoodQ, hneQ⟩ := ih _ hT T rfl l Q hQl
        have hdeg := bracket_support i j l hl
        refine ⟨by rw [← hP, wt_cons]; omega, ?_, hneQ⟩
        intro hg
        have hgt := hgoodQ hg
        rw [← hP, good_cons]
        refine ⟨?_, hgt⟩
        by_contra! hj0
        have hT0 : T = 0 := by
          by_contra hT0
          obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hT0
          exact (not_lt_of_ge (hj0.trans (least_deg (hj p hp)))) (hgt p hp)
        rw [hT0, act_zero] at hQl
        have heq : Q = {l} := Finset.mem_singleton.mp (Finsupp.support_single_subset hQl)
        have hl0 := hg l (heq.symm ▸ Multiset.mem_singleton.mpr rfl)
        have hij := least_deg hji.le
        omega

private lemma rep_support (n : ℤ) (x : SL) (P Q : Raw)
    (hq : Q ∈ (bwRep loopBasis (current n x) (Finsupp.single P 1)).support) :
    wt Q = wt P - n ∧ (good Q → good P) ∧ Q ≠ 0 := by
  rw [bwRep_single_eq_linearCombination] at hq
  obtain ⟨i, hi, hQi⟩ := linearCombination_support_card_le_aux _ _ _ hq
  have hi' : deg i = n := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hi) (repr_current _ _ _ h)
  simpa [hi'] using act_support i P Q hQi

/- Monomials containing a nonnegative mode vanish in the vacuum quotient.
The restricted dual consists of finitely supported coefficients on the remaining monomials. -/
private abbrev Good := {P : Raw // good P}
private abbrev VacuumDual := Good →₀ ℂ

private lemma wt_nonneg (P : Raw) (hg : good P) : 0 ≤ wt P := by
  induction P using Multiset.induction_on with
  | empty => simp [wt_zero]
  | cons i P ih =>
    obtain ⟨hi, hP⟩ := (good_cons i P).mp hg
    have := ih hP
    rw [wt_cons]
    omega

private def words : ℕ → Finset Raw
  | 0 => {0}
  | n + 1 => insert 0
      (((Finset.Icc (-((n : ℤ) + 1)) (-1) ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ words n).image
       fun p => idx p.1.1 p.1.2 ::ₘ p.2)

private lemma words_mem (n : ℕ) (P : Raw) (hg : good P) (hw : wt P ≤ n) :
    P ∈ words n := by
  induction n generalizing P with
  | zero =>
    induction P using Multiset.induction_on with
    | empty => simp [words]
    | cons i P ih =>
      obtain ⟨hi, hg⟩ := (good_cons i P).mp hg
      have := wt_nonneg P hg
      rw [wt_cons] at hw
      omega
  | succ n ih =>
    cases P using Multiset.induction_on with
    | empty => simp [words]
    | cons i P =>
      obtain ⟨hi, hP⟩ := (good_cons i P).mp hg
      have hn := wt_nonneg P hP
      rw [wt_cons] at hw
      have hP' := ih P hP (by omega)
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      refine ⟨((deg i, (ofLex i).2), P), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
        exact ⟨⟨by omega, by omega⟩, hP'⟩
      · rfl

private def fiber (d : ℤ) : Set Good := {P | wt P.val = d}

private lemma finiteFiber (d : ℤ) : (fiber d).Finite := by
  apply ((words d.toNat).finite_toSet.preimage_embedding (Function.Embedding.subtype good)).subset
  intro P hP
  apply words_mem _ _ P.property
  change wt P.val = d at hP
  omega

private def W (d : ℤ) : Submodule ℂ VacuumDual := Finsupp.supported ℂ ℂ (fiber d)

private lemma W_internal : DirectSum.IsInternal W := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro d
    refine (Finsupp.disjoint_supported_supported
      (Set.disjoint_left.mpr (fun P hp hn => hn hp) : Disjoint (fiber d) (fiber d)ᶜ)).mono_right ?_
    apply iSup_le
    intro l
    apply iSup_le
    intro hld
    apply Finsupp.supported_mono
    intro P hp
    exact fun hd => hld (hp.symm.trans hd)
  · have hu : (⋃ d, fiber d) = Set.univ := by
      ext P
      simp [fiber]
    change (⨆ d : ℤ, Finsupp.supported ℂ ℂ (fiber d)) = ⊤
    rw [← Finsupp.supported_iUnion, hu, Finsupp.supported_univ]

private lemma W_neg (d : ℤ) (hd : d < 0) : W d = ⊥ := by
  have hf : fiber d = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro P hp
    have hP := wt_nonneg P.val P.property
    change wt P.val = d at hp
    omega
  simp [W, hf]

private lemma W_finite (d : ℤ) : Module.Finite ℂ (W d) := by
  letI : Finite (fiber d) := (finiteFiber d).to_subtype
  exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp (R := ℂ) (M := ℂ) (fiber d)).symm

private def evalGood (P : Raw) : VacuumDual →ₗ[ℂ] ℂ := by
  classical
  exact if hp : good P then Finsupp.lapply ⟨P, hp⟩ else 0

private def pair : VacuumDual →ₗ[ℂ] RawSpace →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ evalGood).flip

private lemma pair_single (v : VacuumDual) (P : Raw) :
    pair v (Finsupp.single P 1) = evalGood P v := by
  simp [pair]

private lemma pair_good (v : VacuumDual) (P : Good) :
    pair v (Finsupp.single P.val 1) = v P := by
  simp [pair_single, evalGood, P.property]

private lemma pair_inj : Function.Injective pair := by
  intro v w h
  ext P
  simpa [pair_good] using LinearMap.congr_fun h (Finsupp.single P.val 1)

private def rep (n : ℤ) (x : SL) : Module.End ℂ RawSpace :=
  bwRep loopBasis (current n x)

private lemma paired_support (n : ℤ) (x : SL) (v : VacuumDual) (P : Raw)
    (hp : pair v (rep n x (Finsupp.single P 1)) ≠ 0) :
    ∃ Q ∈ v.support, wt Q.val = wt P - n ∧ good P ∧ Q.val ≠ 0 := by
  classical
  unfold pair at hp
  simp only [LinearMap.flip_apply, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply] at hp
  obtain ⟨Q, hQ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  by_cases hg : good Q
  · have hval : v ⟨Q, hg⟩ ≠ 0 := by
      intro hz
      exact hne (by simp [evalGood, hg, hz])
    obtain ⟨hw, hgP, hQ0⟩ := rep_support n x P Q hQ
    exact ⟨⟨Q, hg⟩, Finsupp.mem_support_iff.mpr hval, hw, hgP hg, hQ0⟩
  · exact False.elim (hne (by simp [evalGood, hg]))

/- Transpose the action after reversing loop degree. The minus sign restores the bracket. -/
private def D (n : ℤ) (x : SL) (v : VacuumDual) : VacuumDual := by
  classical
  refine Finsupp.onFinset
    (v.support.biUnion fun Q => (finiteFiber (wt Q.val - n)).toFinset)
    (fun P => -(pair v (rep (-n) x (Finsupp.single P.val 1)))) ?_
  intro P hp
  obtain ⟨Q, hQ, heq, _, _⟩ := paired_support (-n) x v P.val (neg_ne_zero.mp hp)
  apply Finset.mem_biUnion.mpr
  refine ⟨Q, hQ, (finiteFiber (wt Q.val - n)).mem_toFinset.mpr ?_⟩
  change wt P.val = wt Q.val - n
  omega

private lemma D_apply (n : ℤ) (x : SL) (v : VacuumDual) (P : Good) :
    D n x v P = -(pair v (rep (-n) x (Finsupp.single P.val 1))) := rfl

private lemma pair_D (n : ℤ) (x : SL) (v : VacuumDual) (u : RawSpace) :
    pair (D n x v) u = -(pair v (rep (-n) x u)) := by
  classical
  suffices hh : pair (D n x v) = -(pair v).comp (rep (-n) x) by
    exact LinearMap.congr_fun hh u
  apply Finsupp.basisSingleOne.ext
  intro P
  simp only [Finsupp.coe_basisSingleOne, LinearMap.neg_apply, LinearMap.comp_apply]
  by_cases hg : good P
  · rw [pair_single]
    simpa only [evalGood, dif_pos hg, Finsupp.lapply_apply] using D_apply n x v ⟨P, hg⟩
  · rw [pair_single, evalGood, dif_neg hg, LinearMap.zero_apply]
    by_contra hn
    have hp : pair v (rep (-n) x (Finsupp.single P 1)) ≠ 0 :=
      fun he => hn (by rw [he, neg_zero])
    exact hg (paired_support (-n) x v P hp).choose_spec.2.2.1

private def DLinear (n : ℤ) (x : SL) : Module.End ℂ VacuumDual where
  toFun := D n x
  map_add' v w := by
    ext P
    simp only [D_apply, Finsupp.add_apply, map_add, LinearMap.add_apply]
    abel
  map_smul' c v := by
    ext P
    simp [D_apply]

private def DMode (n : ℤ) : SL →ₗ[ℂ] Module.End ℂ VacuumDual where
  toFun := DLinear n
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Finsupp.ext
    intro P
    change D n (x + y) v P = D n x v P + D n y v P
    simp only [D_apply, rep, map_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    apply Finsupp.ext
    intro P
    change D n (c • x) v P = c • D n x v P
    simp [D_apply, rep]

private def A : ModeAction SL VacuumDual 0 where
  mode := DMode
  comm m n x y v := by
    have hz : (if m + n = 0 then (m • (0 : LinearMap.BilinForm ℂ SL) x y) • v else 0) = 0 := by
      split <;> simp
    rw [hz, add_zero]
    change D m x (D n y v) - D n y (D m x v) = D (m + n) ⁅x, y⁆ v
    apply pair_inj
    apply LinearMap.ext
    intro u
    simp only [map_sub, LinearMap.sub_apply, pair_D]
    have hc := bwRep_comm loopBasis (current (-m) x) (current (-n) y) u
    rw [current_bracket] at hc
    rw [show -(m + n) = (-m) + (-n) by ring]
    change _ = -(pair v (bwRep loopBasis (current (-m + -n) ⁅x, y⁆) u))
    rw [← hc, map_sub]
    simp only [rep]
    abel

private lemma graded (n d : ℤ) (x : SL) (v : VacuumDual) (hv : v ∈ W d) :
    A.mode n x v ∈ W (d - n) := by
  intro P hP
  have hn : pair v (rep (-n) x (Finsupp.single P.val 1)) ≠ 0 := by
    have hP' : D n x v P ≠ 0 := Finsupp.mem_support_iff.mp hP
    rwa [D_apply, neg_ne_zero] at hP'
  obtain ⟨Q, hQ, hw, _, _⟩ := paired_support (-n) x v P.val hn
  have hd : wt Q.val = d := hv hQ
  change wt P.val = d - n
  omega

private def vac : Good := ⟨0, good_zero⟩

private def U : Submodule ℂ VacuumDual := Finsupp.supported ℂ ℂ {vac}

private lemma U_stable (n : ℤ) (x : SL) (v : VacuumDual) (hv : v ∈ U) :
    A.mode n x v ∈ U := by
  suffices hzero : D n x v = 0 by
    change D n x v ∈ U
    rw [hzero]
    exact U.zero_mem
  ext P
  rw [D_apply, Finsupp.zero_apply, neg_eq_zero]
  by_contra hn
  obtain ⟨Q, hQ, _, _, hQ0⟩ := paired_support (-n) x v P.val hn
  have heq : Q = vac := hv hQ
  exact hQ0 (by simp [heq, vac])

set_option maxRecDepth 4096 in
private lemma U_singular (v : VacuumDual) (hv : Singular A v) : v ∈ U := by
  intro P hP
  change P = vac
  by_contra hn
  have hP0 : P.val ≠ 0 := fun hp => hn (Subtype.ext hp)
  let i := P.val.toFinset.min' (Multiset.toFinset_nonempty.mpr hP0)
  let T := P.val.erase i
  have hPT : i ::ₘ T = P.val := Multiset.cons_erase (min_mem_multiset hP0)
  have hT : good T := fun j hj => P.property j (Multiset.mem_of_mem_erase hj)
  have hpos : 0 < -deg i := neg_pos.mpr (P.property i (min_mem_multiset hP0))
  have hz := congrArg (fun w : VacuumDual => w ⟨T, hT⟩)
    (hv (-deg i) hpos (slBasis (ofLex i).2))
  change D (-deg i) (slBasis (ofLex i).2) v ⟨T, hT⟩ = 0 at hz
  rw [D_apply, neg_neg, rep, ← loopBasis_apply i, bwRep_basis_single,
    act_of_le_all loopBasis i T (min_le_erase hP0), hPT, pair_good, neg_eq_zero] at hz
  exact (Finsupp.mem_support_iff.mp hP) hz

private lemma U_ne_top : U ≠ ⊤ := by
  intro hu
  let P : Good := ⟨{idx (-1) 0}, by
    change good (idx (-1) 0 ::ₘ 0)
    rw [good_cons]
    exact ⟨by norm_num [deg, idx], good_zero⟩⟩
  have hmem : Finsupp.single P (1 : ℂ) ∈ U := by simp [hu]
  have heq : P = vac := hmem (by simp)
  have := congrArg (fun p : Good => p.val.card) heq
  simp [P, vac] at this



end

end OMA.P_mo_449224

open OMA.P_mo_449224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449224.main) := by
  intro hm
  haveI : Module.Finite ℂ SL := Module.Finite.of_basis slBasis
  exact U_ne_top (hm SL VacuumDual slSimple 0 LinearMap.BilinForm.isSymm_zero
    (by intro x y z; simp) A W W_internal W_neg W_finite graded U U_stable U_singular)
